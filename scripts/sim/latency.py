#!/usr/bin/env python3
"""Reproducible division-latency measurement for external and local dividers.

The script extends the existing FPU test flow with latency measurements:

* generates the SystemVerilog wrappers with Mill (the emitters live under
  third_party/{hardfloat,fudian}/emit; the local fpu.FDivMultiCycle emitter
  writes generated/sv/<format>/FDivMultiCycleV*.sv);
* builds one Verilator model per (version, format);
* generates deterministic division vectors, runs every vector, validates the
  result bits and exception flags against the exact RNE reference, and writes
  raw results plus condition-to-latency summaries under the work directory.

Only division is measured.  There is no square-root path in this script.

Latency convention
------------------
Cycle i is the cycle in which `in_valid && in_ready` is sampled high.  The
reported out_valid_latency is the smallest N such that `out_valid` is sampled
high in cycle i+N.  hardfloat, fdiv.multicycle.v1 and fudian all expose a
result in a well-defined cycle; their harness records the corresponding
result_latency and samples the result on that cycle.  fudian updates io_res
one cycle after out_valid (its result_latency is therefore out_valid_latency
+ 1); hardfloat, CVFPU and the local multi-cycle versions have
result_latency == out_valid_latency.

Examples
--------
    python3 scripts/sim/latency.py
    python3 scripts/sim/latency.py --design fdiv.multicycle.v1 --format fp32
    python3 scripts/sim/latency.py --design fudian --format fp32
    python3 scripts/sim/latency.py --design hardfloat_f64
    python3 scripts/sim/latency.py --rebuild-rtl --rebuild-sim
    python3 scripts/sim/latency.py --no-build

Outputs (under --work-dir, default out/latency):
    vectors/<format>.vec            generated division vectors
    results/<model>.csv             raw per-vector observations
    summary.csv                     counts by condition/category and latency
    summary.txt                     human-readable grouped summary
    mismatches.csv                  validation failures (if any)
    logs/                           emitter and Verilator build logs

Extension points
----------------
* Add a static design/format in _STATIC_MODELS and register its RTL
  generation group in RTL_GROUPS.
* Add a local multi-cycle version by adding FDivMultiCycleV<N>.scala and
  registering it in the fpu.FDivMultiCycle emitter; its fp32/fp64 models are
  discovered automatically from the source tree.
* Add a format in fp_ref.FMTS and an emitter entry for it.
* Add a new harness by adding an #elif branch to scripts/sim/latency_tb.cpp.in
  and registering its macro in HARNESS_MACROS; each branch prints the five
  CSV columns documented in the template.
* Add a vector condition category in generate_vectors().
"""
from __future__ import annotations

import argparse
import csv
import io
import os
import random
import shutil
import subprocess
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
DEFAULT_WORK = ROOT / "out" / "latency"

sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import fp_ref as ref
from versions import chisel_top, discover_versions, split_version

DEFAULT_SEED = 20261219
DEFAULT_RANDOM_DIV = 40


# ===========================================================================
# Exact reference result (division only)
# ===========================================================================
def reference_div_bits(ra: int, rb: int, f: dict) -> int:
    """Exact RNE quotient bits for raw operands ra/rb in fp_ref format f."""
    return ref.ieee_div_modes(ra, rb, f, ["rne"])[0][1]


def reference_div_flags(ra: int, rb: int, f: dict) -> int:
    """Exception-flag vector {invalid, div0, overflow, underflow, inexact}."""
    invalid, divzero, overflow, underflow, inexact = ref.div_flags(
        ra, rb, f, "rne", tininess="after",
    )
    return ((int(invalid) << 4)
            | (int(divzero) << 3)
            | (int(overflow) << 2)
            | (int(underflow) << 1)
            | int(inexact))


def reference_matches(expected: int, got: int, f: dict) -> bool:
    """NaNs only need to be NaN; all other results are compared bit-for-bit."""
    if ref.is_nan(expected, f):
        return ref.is_nan(got, f)
    return expected == got


# ===========================================================================
# Deterministic, implementation-independent division vectors
# ===========================================================================
@dataclass(frozen=True)
class Vector:
    category: str
    a: int
    b: int


class Format:
    """A format from fp_ref.FMTS plus convenient raw-bit helpers."""

    def __init__(self, name: str):
        if name not in ref.FMTS:
            raise ValueError(f"unknown format {name!r}; choices: {sorted(ref.FMTS)}")
        self.name = name
        self.d = ref.FMTS[name]
        self.width = self.d["width"]
        self.eBits = self.d["eBits"]
        self.mBits = self.d["mBits"]
        self.pad = self.d["pad"]
        self.bias = self.d["bias"]
        self.eMask = (1 << self.eBits) - 1
        self.eMax = self.eMask - 1          # largest normal biased exponent
        self.maxMan = (1 << self.mBits) - 1
        self.precision = self.mBits + 1     # significand bits incl. hidden 1
        self.minNormExp = 1 - self.bias
        self.maxNormExp = self.eMax - self.bias
        self.hexw = (self.width + 3) // 4

    def enc(self, sign: int, exp: int, man: int) -> int:
        return ref.encode(sign, exp, man, self.d)

    def classify(self, raw: int):
        return ref.classify(raw, self.d)

    def is_subnormal(self, raw: int) -> bool:
        return self.classify(raw)[0] == "subnormal"

    @property
    def pat(self) -> dict:
        m, eMask, eMax, bias = self.mBits, self.eMask, self.eMax, self.bias
        return {
            "zero": self.enc(0, 0, 0),
            "negzero": self.enc(1, 0, 0),
            "min_sub": self.enc(0, 0, 1),
            "max_sub": self.enc(0, 0, (1 << m) - 1),
            "sub2": self.enc(0, 0, 2),
            "min_norm": self.enc(0, 1, 0),
            "max_norm": self.enc(0, eMax, (1 << m) - 1),
            "one": self.enc(0, bias, 0),
            "two": self.enc(0, bias + 1, 0),
            "negone": self.enc(1, bias, 0),
            "inf": self.enc(0, eMask, 0),
            "neginf": self.enc(1, eMask, 0),
            "qnan": ref.nan_bits(self.d),
            "snan": self.enc(0, eMask, 1),
        }


def _rand_sign(rng: random.Random) -> int:
    return rng.getrandbits(1)


def _pair_with_borrow(fmt: Format, rng: random.Random, borrow: int):
    """Random (fa, fb) such that (fa < fb) == bool(borrow)."""
    fa = rng.getrandbits(fmt.mBits)
    fb = rng.getrandbits(fmt.mBits)
    if borrow:
        if fa >= fb:
            fa, fb = fb, fa
        if fa == fb:
            if fb < fmt.maxMan:
                fb += 1
            else:
                fa = fmt.maxMan - 1
    else:
        if fa < fb:
            fa, fb = fb, fa
    assert (fa < fb) == bool(borrow)
    return fa, fb


def _div_normal_pair(fmt: Format, rng: random.Random, target_exp: int,
                     borrow: int):
    """Construct normal a,b with result exponent target_exp and borrow bit."""
    eb_exp = rng.randint(1, fmt.eMax)
    ea_exp = target_exp + eb_exp + borrow
    if not (1 <= ea_exp <= fmt.eMax):
        return None
    fa, fb = _pair_with_borrow(fmt, rng, borrow)
    a = fmt.enc(_rand_sign(rng), ea_exp, fa)
    b = fmt.enc(_rand_sign(rng), eb_exp, fb)
    return a, b


def generate_vectors(fmt_name: str, seed: int = DEFAULT_SEED,
                     random_div: int = DEFAULT_RANDOM_DIV) -> list[Vector]:
    """Generate the deterministic division latency vector set for one format.

    Categories:
      div_norm_sig_ge         normal operands/result, sigA >= sigB
      div_norm_sig_lt         normal operands/result, sigA <  sigB
      div_subres              normal operands, tiny/subnormal result
      div_overflow            normal operands, overflow result
      div_underflow_zero      normal operands, underflow-to-zero result
      div_special             special value, no subnormal operand
      div_subinput_*          at least one subnormal operand
    """
    fmt = Format(fmt_name)
    rng = random.Random(f"{seed}:{fmt_name}")
    p = fmt.pat
    vectors: list[Vector] = []

    def add(category: str, a: int, b: int):
        vectors.append(Vector(category, a, b))

    # ------------------------------------------------------------------
    # Normal operands, normal result.
    # finalExp = Ea - Eb - (fa < fb); choose a normal exponent and derive Ea.
    # ------------------------------------------------------------------
    for category, borrow in (("div_norm_sig_ge", 0), ("div_norm_sig_lt", 1)):
        made = 0
        tries = 0
        while made < random_div and tries < 1_000_000:
            tries += 1
            target = rng.randint(fmt.minNormExp, fmt.maxNormExp)
            pair = _div_normal_pair(fmt, rng, target, borrow)
            if pair is None:
                continue
            add(category, *pair)
            made += 1
        if made != random_div:
            raise RuntimeError(
                f"could only generate {made}/{random_div} {category} vectors "
                f"for {fmt.name}"
            )

    # ------------------------------------------------------------------
    # Normal operands, subnormal/tiny result.
    # Sweep finalExp across the entire subnormal range, both borrow cases.
    # The boundary value may round to zero; it remains in this category
    # because it follows the same tiny-result path in the implementations.
    # ------------------------------------------------------------------
    eb_exp = fmt.bias + fmt.precision + 1
    if not (1 <= eb_exp <= fmt.eMax):
        raise RuntimeError(f"format {fmt.name}: cannot choose subnormal sweep exponent")
    for final_exp in range(-fmt.bias, -(fmt.bias + fmt.precision) - 1, -1):
        for borrow in (0, 1):
            ea_exp = final_exp + eb_exp + borrow
            if not (1 <= ea_exp <= fmt.eMax):
                continue
            fa, fb = _pair_with_borrow(fmt, rng, borrow)
            a = fmt.enc(_rand_sign(rng), ea_exp, fa)
            b = fmt.enc(_rand_sign(rng), eb_exp, fb)
            add("div_subres", a, b)

    # ------------------------------------------------------------------
    # Normal operands, overflow and underflow-to-zero results.
    # ------------------------------------------------------------------
    for delta in (0, 1, 2, 3, 5, 10, 30):
        final_exp = -(fmt.bias + fmt.precision) - 1 - delta
        for borrow in (0, 1):
            ea_exp = 1
            eb_exp = ea_exp - final_exp - borrow
            if not (1 <= eb_exp <= fmt.eMax):
                continue
            fa, fb = _pair_with_borrow(fmt, rng, borrow)
            a = fmt.enc(_rand_sign(rng), ea_exp, fa)
            b = fmt.enc(_rand_sign(rng), eb_exp, fb)
            add("div_underflow_zero", a, b)

    overflow_exps = sorted({fmt.bias + 1, fmt.bias + 2,
                            fmt.bias + 10, fmt.eMax - 2})
    for final_exp in overflow_exps:
        if final_exp <= fmt.bias:
            continue
        for borrow in (0, 1):
            ea_exp = final_exp + 1 + borrow  # Eb = 1
            if not (1 <= ea_exp <= fmt.eMax):
                continue
            fa, fb = _pair_with_borrow(fmt, rng, borrow)
            a = fmt.enc(_rand_sign(rng), ea_exp, fa)
            b = fmt.enc(_rand_sign(rng), 1, fb)
            add("div_overflow", a, b)

    # ------------------------------------------------------------------
    # Special values, with and without subnormal operands.
    # ------------------------------------------------------------------
    special = [p["zero"], p["negzero"], p["inf"], p["neginf"],
               p["qnan"], p["snan"]]
    others = [p["one"], p["negone"], p["min_norm"], p["max_norm"],
              p["min_sub"], p["max_sub"]]

    def add_special_pair(a: int, b: int):
        cat = ("div_subinput_special"
               if fmt.is_subnormal(a) or fmt.is_subnormal(b)
               else "div_special")
        add(cat, a, b)

    for a in special:
        for b in special + others:
            add_special_pair(a, b)
    for a in others:
        for b in special:
            add_special_pair(a, b)

    # Subnormal inputs with a normal result.
    for a, b in [
        (p["min_sub"], p["min_sub"]),
        (p["max_sub"], p["max_sub"]),
        (p["min_sub"], p["max_sub"]),
        (p["max_sub"], p["min_sub"]),
        (p["min_sub"], p["sub2"]),
        (p["max_sub"], p["sub2"]),
        (p["min_sub"], p["min_norm"]),
        (p["max_sub"], p["min_norm"]),
        (p["min_norm"], p["max_sub"]),
        (p["one"], p["max_sub"]),
        (p["min_norm"], p["min_sub"]),
    ]:
        add("div_subinput_normal_result", a, b)

    # Subnormal inputs with a subnormal result.
    for a, b in [
        (p["min_sub"], p["one"]),
        (p["max_sub"], p["one"]),
        (p["max_sub"], p["two"]),
        (p["max_sub"], fmt.enc(0, fmt.bias + 2, 0)),
        (p["sub2"], p["one"]),
    ]:
        add("div_subinput_subres", a, b)

    # Subnormal divisor causing overflow.
    for a, b in [
        (p["one"], p["min_sub"]),
        (p["max_norm"], p["min_sub"]),
        (p["one"], p["sub2"]),
    ]:
        add("div_subinput_overflow", a, b)

    # Subnormal dividend causing underflow to zero.
    for a, b in [
        (p["min_sub"], p["max_norm"]),
        (p["max_sub"], p["max_norm"]),
        (p["min_sub"], p["max_norm"]),
    ]:
        add("div_subinput_underflow_zero", a, b)

    return vectors


def write_vectors(path: Path, fmt_name: str, vectors: list[Vector]):
    fmt = Format(fmt_name)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as fh:
        fh.write("# category a_hex b_hex\n")
        for v in vectors:
            fh.write(
                f"{v.category} {v.a:0{fmt.hexw}x} {v.b:0{fmt.hexw}x}\n"
            )


def category_counts(vectors: list[Vector]) -> Counter:
    return Counter(v.category for v in vectors)


# ===========================================================================
# Model configuration
# ===========================================================================
@dataclass(frozen=True)
class Model:
    """One compiled (implementation, format) divider model."""

    version: str
    fmt: str
    top: str
    rtl_group: str
    rtl_subdir: str
    harness: str

    @property
    def id(self) -> str:
        return f"{self.version}_{self.fmt}"


_STATIC_MODELS = (
    Model("hardfloat_small_1", "fp32", "HardfloatDivSqrtSmall1_fp32",
          "hardfloat", "hardfloat_small_1_fp32", "hardfloat"),
    Model("hardfloat_small_1", "fp64", "HardfloatDivSqrtSmall1_fp64",
          "hardfloat", "hardfloat_small_1_fp64", "hardfloat"),
    Model("hardfloat_small_2", "fp32", "HardfloatDivSqrtSmall2_fp32",
          "hardfloat", "hardfloat_small_2_fp32", "hardfloat"),
    Model("hardfloat_small_2", "fp64", "HardfloatDivSqrtSmall2_fp64",
          "hardfloat", "hardfloat_small_2_fp64", "hardfloat"),
    Model("hardfloat_f64", "fp64", "HardfloatDivSqrtF64_fp64",
          "hardfloat", "hardfloat_f64_fp64", "hardfloat"),
    Model("fudian", "fp32", "FudianFDIV_fp32",
          "fudian", "fudian_fdiv_fp32", "fudian"),
    Model("fudian", "fp64", "FudianFDIV_fp64",
          "fudian", "fudian_fdiv_fp64", "fudian"),
    Model("fdiv.cvfpu", "fp32", "CvfpuFDIV_fp32",
          "cvfpu_fdiv", "cvfpu_fdiv_fp32", "fdiv_multi"),
    Model("fdiv.cvfpu", "fp64", "CvfpuFDIV_fp64",
          "cvfpu_fdiv", "cvfpu_fdiv_fp64", "fdiv_multi"),
    Model("fdiv.cvfpu.th32", "fp32", "CvfpuFDIVTH32_fp32",
          "cvfpu_fdiv", "cvfpu_fdiv_th32_fp32", "fdiv_multi"),
)

# The local multi-cycle divider is not hardcoded to a version list.  Source
# discovery uses the same FDivMultiCycleV*.scala convention as the rest of the
# test flow (scripts/versions.py).  Only the fp32/fp64 formats also covered by
# the static external divider models are measured by default.
MULTICYCLE_FORMATS = ("fp32", "fp64")


def discover_multicycle_models() -> tuple[Model, ...]:
    models = []
    for version in discover_versions(family="fdiv.multicycle"):
        top = chisel_top(version)
        local = split_version(version)[1]
        for fmt in MULTICYCLE_FORMATS:
            models.append(Model(
                version, fmt, top, "fpu_multicycle",
                f"fdiv_multicycle_{local}_{fmt}", "fdiv_multi",
            ))
    return tuple(models)


MODELS = (*_STATIC_MODELS, *discover_multicycle_models())

# Each group describes how to generate its SystemVerilog:
#   cmd      -- command prefix; for output="work_rtl" the RTL root is appended
#   output   -- "work_rtl": emitter writes into <work>/rtl directly
#               "generated": emitter writes generated/sv/<fmt>/<top>.sv and
#                            the selected files are copied into <work>/rtl
#               "filelist": static RTL sources listed in filelist (plus -I
#                           dirs); nothing is generated or copied
RTL_GROUPS = {
    "hardfloat": dict(
        cwd=ROOT / "third_party" / "hardfloat",
        cmd=["mill", "-i", "emit.runMain", "hardfloatemit.HardfloatFDIVEmit"],
        output="work_rtl",
    ),
    "fudian": dict(
        cwd=ROOT / "third_party" / "fudian",
        cmd=["mill", "-i", "emit.runMain", "fudianemit.FudianFDIVEmit"],
        output="work_rtl",
    ),
    "fpu_multicycle": dict(
        cwd=ROOT,
        cmd=["mill", "-i", "fpu.runMain", "fpu.FDivMultiCycle"],
        output="generated",
    ),
    "cvfpu_fdiv": dict(
        output="filelist",
        filelist=ROOT / "third_party" / "cvfpu" / "filelist.f",
        incdirs=(ROOT / "third_party" / "cvfpu" / "cvfpu" / "src"
                 / "common_cells" / "include",),
    ),
}

HARNESS_TEMPLATE = HERE / "latency_tb.cpp.in"
HARNESS_MACROS = {
    "hardfloat": "LATENCY_HARNESS_HARDFLOAT",
    "fudian": "LATENCY_HARNESS_FUDIAN",
    "fdiv_multi": "LATENCY_HARNESS_FDIV_MULTI",
}

SUMMARY_FIELDS = [
    "version", "format", "category",
    "out_valid_latency", "result_latency", "count",
]
MISMATCH_FIELDS = [
    "model", "version", "format", "category", "a", "b",
    "expected", "got", "expected_flags", "got_flags",
]


def _run(cmd, cwd: Path, log_path: Path, what: str) -> subprocess.CompletedProcess:
    """Run a build/emit subprocess, saving its complete log on disk."""
    log_path.parent.mkdir(parents=True, exist_ok=True)
    cp = subprocess.run(
        [str(x) for x in cmd], cwd=cwd, text=True, capture_output=True
    )
    log_path.write_text(cp.stdout + ("\n" if cp.stdout and cp.stderr else "") + cp.stderr)
    if cp.returncode != 0:
        tail = "\n".join((cp.stdout + cp.stderr).splitlines()[-30:])
        raise SystemExit(
            f"{what} failed (exit {cp.returncode}); log: {log_path}\n{tail}"
        )
    return cp


# ===========================================================================
# RTL generation and Verilator builds
# ===========================================================================
def _filelist_sources(cfg: dict) -> list[Path]:
    """Resolve a filelist relative to the repo root."""
    flist = Path(cfg["filelist"])
    if not flist.is_file():
        raise SystemExit(f"RTL filelist not found: {flist}")
    sources = []
    for raw in flist.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        sources.append(ROOT / line)
    if not sources:
        raise SystemExit(f"empty RTL filelist: {flist}")
    return sources


def _check_filelist_models(models: list[Model]) -> None:
    checked = set()
    for model in models:
        cfg = RTL_GROUPS[model.rtl_group]
        if cfg["output"] != "filelist" or model.rtl_group in checked:
            continue
        checked.add(model.rtl_group)
        missing_sources = [p for p in _filelist_sources(cfg) if not p.is_file()]
        if missing_sources:
            raise SystemExit(
                f"{model.rtl_group}: missing RTL sources: "
                + ", ".join(str(p) for p in missing_sources[:5])
            )


def _emit_group(group: str, group_models: list[Model], rtl_root: Path,
                logs: Path) -> None:
    cfg = RTL_GROUPS[group]
    cmd = list(cfg["cmd"])
    if cfg["output"] == "work_rtl":
        cmd.append(str(rtl_root))
    elif cfg["output"] != "generated":
        raise SystemExit(f"unknown RTL_GROUPS output style: {cfg['output']}")

    _run(cmd, cwd=cfg["cwd"], log_path=logs / f"emit-{group}.log",
         what=f"{group} RTL emitter")

    if cfg["output"] == "generated":
        # The local fpu emitter always writes generated/sv/<format>/; copy the
        # selected models into the common work/rtl layout used by build_sim().
        for model in group_models:
            src = ROOT / "generated" / "sv" / model.fmt / f"{model.top}.sv"
            if not src.is_file():
                raise SystemExit(
                    f"{group} emitter finished but {src} is missing"
                )
            dst_dir = rtl_root / model.rtl_subdir
            dst_dir.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst_dir / src.name)


def ensure_rtl(models: list[Model], rtl_root: Path, logs: Path,
               no_build: bool, rebuild_rtl: bool) -> None:
    _check_filelist_models(models)

    def is_filelist(m: Model) -> bool:
        return RTL_GROUPS[m.rtl_group]["output"] == "filelist"

    def missing(ms):
        return [m for m in ms
                if not is_filelist(m) and
                not (rtl_root / m.rtl_subdir / f"{m.top}.sv").is_file()]

    groups = set()
    if rebuild_rtl:
        groups = {m.rtl_group for m in models if not is_filelist(m)}
    else:
        groups = {m.rtl_group for m in missing(models)}
    if not groups:
        return
    if no_build:
        names = ", ".join(m.id for m in missing(models)) or "selected models"
        raise SystemExit(
            f"generated RTL is missing for {names}; rerun without --no-build "
            "(or pass --rebuild-rtl)"
        )
    if shutil.which("mill") is None:
        raise SystemExit("mill not found; cannot generate RTL")

    rtl_root.mkdir(parents=True, exist_ok=True)
    for group in sorted(groups):
        group_models = [m for m in models if m.rtl_group == group]
        print(f"RTL: emitting {group} SystemVerilog -> {rtl_root}", flush=True)
        _emit_group(group, group_models, rtl_root, logs)

    still_missing = missing(models)
    if still_missing:
        raise SystemExit(
            "emitter finished but required top files are missing: "
            + ", ".join(m.id for m in still_missing)
        )


def build_sim(model: Model, rtl_root: Path, work: Path, logs: Path,
              jobs: int, no_build: bool, rebuild_sim: bool) -> Path:
    cfg = RTL_GROUPS[model.rtl_group]
    incdirs: list[Path] = []
    extra_deps: list[Path] = []
    if cfg["output"] == "filelist":
        svs = _filelist_sources(cfg)
        missing_sources = [p for p in svs if not p.is_file()]
        if missing_sources:
            raise SystemExit(
                f"missing CVFPU RTL sources: "
                + ", ".join(str(p) for p in missing_sources[:5])
            )
        incdirs = [Path(d) for d in cfg.get("incdirs", ())]
        extra_deps = [Path(cfg["filelist"])]
    else:
        sv_dir = rtl_root / model.rtl_subdir
        svs = sorted(sv_dir.glob("*.sv"))
        if not svs:
            raise SystemExit(f"no generated SV sources found in {sv_dir}")

    fmt = Format(model.fmt)
    sim_dir = work / "sim" / model.id
    sim_dir.mkdir(parents=True, exist_ok=True)
    exe = sim_dir / "sim"
    cpp = sim_dir / "sim.cpp"
    template = HARNESS_TEMPLATE
    try:
        harness_macro = HARNESS_MACROS[model.harness]
    except KeyError:
        raise SystemExit(f"unknown harness {model.harness!r} for {model.id}")
    cpp_text = (
        template.read_text()
        .replace("@TOP@", model.top)
        .replace("@HEXW@", str(fmt.hexw))
        .replace("@HARNESS_MACRO@", harness_macro)
    )
    if not cpp.exists() or cpp.read_text() != cpp_text:
        cpp.write_text(cpp_text)

    deps = [cpp, template, *svs, *extra_deps]
    stale = not exe.exists() or rebuild_sim
    if not stale and not no_build:
        exe_mtime = exe.stat().st_mtime
        stale = any(p.stat().st_mtime > exe_mtime for p in deps)
    if not stale:
        return exe
    if no_build:
        raise SystemExit(
            f"Verilator simulator for {model.id} is missing or stale ({exe}); "
            "rerun without --no-build"
        )
    if shutil.which("verilator") is None:
        raise SystemExit("verilator not found; cannot build the simulator")

    print(f"SIM: building {model.id}", flush=True)
    cmd = [
        "verilator", "--cc", "--exe", "--build",
        "-j", str(jobs), "-O2", "-Wno-fatal",
        "--top-module", model.top,
        "--Mdir", str(sim_dir), "-o", "sim",
        *[f"-I{d}" for d in incdirs],
        *[str(p) for p in svs], str(cpp),
    ]
    _run(cmd, cwd=sim_dir, log_path=logs / f"verilator-{model.id}.log",
         what=f"Verilator build {model.id}")
    if not exe.exists():
        raise SystemExit(f"Verilator completed but {exe} was not produced")
    return exe


# ===========================================================================
# Vector generation, simulation, validation
# ===========================================================================
def make_vectors(fmt_name: str, args, work: Path) -> list[Vector]:
    vectors = generate_vectors(
        fmt_name, seed=args.seed, random_div=args.random_div,
    )
    path = work / "vectors" / f"{fmt_name}.vec"
    write_vectors(path, fmt_name, vectors)
    counts = category_counts(vectors)
    print(f"VEC: {fmt_name}: {len(vectors)} vectors -> {path}", flush=True)
    for cat in sorted(counts):
        print(f"       {cat:32s} {counts[cat]}", flush=True)
    return vectors


def run_model(model: Model, exe: Path, vectors: list[Vector],
              vec_path: Path, work: Path, validate: bool):
    print(f"SIM: running {model.id} ({len(vectors)} vectors)", flush=True)
    try:
        cp = subprocess.run(
            [str(exe), str(vec_path)], cwd=work, text=True,
            capture_output=True, timeout=1800,
        )
    except subprocess.TimeoutExpired as exc:
        raise SystemExit(f"simulation timed out for {model.id}: {exc}")
    res_path = work / "results" / f"{model.id}.csv"
    res_path.parent.mkdir(parents=True, exist_ok=True)
    res_path.write_text(cp.stdout)
    if cp.returncode != 0:
        tail = "\n".join((cp.stdout + cp.stderr).splitlines()[-30:])
        raise SystemExit(
            f"simulation failed for {model.id} (exit {cp.returncode})\n{tail}"
        )

    rows = list(csv.DictReader(io.StringIO(cp.stdout)))
    if len(rows) != len(vectors):
        raise SystemExit(
            f"{model.id}: got {len(rows)} result rows for {len(vectors)} vectors"
        )

    fmt = Format(model.fmt)
    observations = []
    mismatches = []
    for row, vec in zip(rows, vectors):
        if row["category"] != vec.category:
            raise SystemExit(
                f"{model.id}: result/vector order mismatch at {vec.category}"
            )
        valid_lat = int(row["out_valid_latency"])
        result_lat = int(row["result_latency"])
        result_bits = int(row["result"], 16)
        flags = int(row["flags"], 16)
        if validate:
            expected = reference_div_bits(vec.a, vec.b, fmt.d)
            expected_flags = reference_div_flags(vec.a, vec.b, fmt.d)
            if (not reference_matches(expected, result_bits, fmt.d)
                    or flags != expected_flags):
                mismatches.append(dict(
                    model=model.id, version=model.version, format=model.fmt,
                    category=vec.category, a=f"{vec.a:x}", b=f"{vec.b:x}",
                    expected=f"{expected:x}", got=f"{result_bits:x}",
                    expected_flags=f"{expected_flags:x}", got_flags=f"{flags:x}",
                ))
        observations.append(dict(
            category=vec.category,
            out_valid_latency=valid_lat, result_latency=result_lat,
            result=result_bits, flags=flags,
        ))
    if validate:
        print(
            f"     validated {len(vectors) - len(mismatches)}/{len(vectors)} "
            f"result+flag vectors"
            + ("" if not mismatches else f", {len(mismatches)} mismatches"),
            flush=True,
        )
    return observations, mismatches


# ===========================================================================
# Summaries
# ===========================================================================
def write_summaries(work: Path, runs):
    """runs: list of (Model, observations)."""
    counts = Counter()
    for model, observations in runs:
        for obs in observations:
            counts[(
                model.version, model.fmt, obs["category"],
                obs["out_valid_latency"], obs["result_latency"],
            )] += 1

    summary_path = work / "summary.csv"
    with open(summary_path, "w", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=SUMMARY_FIELDS)
        writer.writeheader()
        for key in sorted(counts):
            version, fmt_name, category, vlat, rlat = key
            writer.writerow(dict(
                version=version, format=fmt_name, category=category,
                out_valid_latency=vlat, result_latency=rlat,
                count=counts[key],
            ))

    # Human-readable grouped summary.  The per-category values are the
    # condition-to-latency mapping; the final line of each group shows all
    # observed latency values ignoring categories.
    text = []
    per_run = defaultdict(list)
    for model, observations in runs:
        per_run[(model.version, model.fmt)].extend(observations)
    for (version, fmt_name), observations in per_run.items():
        text.append(f"== {version} {fmt_name} ==")
        valid_all = sorted({o["out_valid_latency"] for o in observations})
        result_all = sorted({o["result_latency"] for o in observations})
        text.append(f"-- div: out_valid={valid_all} result={result_all}")
        by_cat = defaultdict(list)
        for o in observations:
            by_cat[o["category"]].append(o)
        for cat in sorted(by_cat):
            cvalid = Counter(o["out_valid_latency"] for o in by_cat[cat])
            cresult = Counter(o["result_latency"] for o in by_cat[cat])
            vtxt = ", ".join(f"{k}x{v}" for k, v in sorted(cvalid.items()))
            rtxt = ", ".join(f"{k}x{v}" for k, v in sorted(cresult.items()))
            text.append(f"   {cat:32s} out_valid=[{vtxt}] result=[{rtxt}]")
        text.append("")
    (work / "summary.txt").write_text("\n".join(text) + "\n")
    return summary_path


# ===========================================================================
# CLI
# ===========================================================================
def build_parser():
    versions = sorted({m.version for m in MODELS})
    formats = sorted({m.fmt for m in MODELS})
    ap = argparse.ArgumentParser(
        description="Measure division latency reproducibly (division only)",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=__doc__.split("Examples\n--------\n", 1)[1].split("Outputs", 1)[0].rstrip(),
    )
    ap.add_argument("--design", action="append", choices=versions,
                    metavar="DESIGN",
                    help="select implementation (repeatable); default: all")
    ap.add_argument("--format", action="append", choices=formats,
                    metavar="FORMAT",
                    help="select format (repeatable); default: all")
    ap.add_argument("--seed", type=int, default=DEFAULT_SEED,
                    help="vector generator seed")
    ap.add_argument("--random-div", type=int, default=DEFAULT_RANDOM_DIV,
                    help="normal division vectors per significand-order class")
    ap.add_argument("--work-dir", type=Path, default=DEFAULT_WORK,
                    help=f"work/output directory (default: {DEFAULT_WORK.relative_to(ROOT)})")
    ap.add_argument("--jobs", type=int,
                    default=min(4, os.cpu_count() or 1),
                    help="parallel jobs passed to Verilator's make")
    ap.add_argument("--no-build", action="store_true",
                    help="never run mill/Verilator; fail if artifacts are missing")
    ap.add_argument("--rebuild-rtl", action="store_true",
                    help="force regeneration of SystemVerilog with Mill")
    ap.add_argument("--rebuild-sim", action="store_true",
                    help="force rebuilding Verilator simulator binaries")
    ap.add_argument("--no-validate", action="store_true",
                    help="skip comparing results against the RNE reference")
    ap.add_argument("--list-designs", action="store_true",
                    help="print configured (version, format) models and exit")
    return ap


def main(argv=None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)

    if args.list_designs:
        for m in MODELS:
            print(f"{m.version:20s} {m.fmt:5s} {m.top:34s} {m.harness}")
        return 0

    if args.random_div < 0:
        ap.error("--random-div must be non-negative")
    if args.jobs <= 0:
        ap.error("--jobs must be positive")

    chosen = [
        m for m in MODELS
        if (not args.design or m.version in args.design)
        and (not args.format or m.fmt in args.format)
    ]
    if not chosen:
        ap.error("no models selected")

    work = args.work_dir.expanduser().resolve()
    rtl_root = work / "rtl"
    logs = work / "logs"
    work.mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)

    ensure_rtl(chosen, rtl_root, logs, args.no_build, args.rebuild_rtl)

    exes = {}
    for model in chosen:
        exes[model.id] = build_sim(
            model, rtl_root, work, logs, args.jobs,
            args.no_build, args.rebuild_sim,
        )

    formats = []
    for model in chosen:
        if model.fmt not in formats:
            formats.append(model.fmt)
    vectors_by_fmt = {}
    for fmt_name in formats:
        vectors_by_fmt[fmt_name] = make_vectors(fmt_name, args, work)

    runs = []
    all_mismatches = []
    for model in chosen:
        vectors = vectors_by_fmt[model.fmt]
        obs, mismatches = run_model(
            model, exes[model.id], vectors,
            work / "vectors" / f"{model.fmt}.vec",
            work, validate=not args.no_validate,
        )
        runs.append((model, obs))
        all_mismatches.extend(mismatches)

    summary_path = write_summaries(work, runs)
    mismatch_path = work / "mismatches.csv"
    if not all_mismatches and mismatch_path.exists():
        mismatch_path.unlink()
    if all_mismatches:
        with open(mismatch_path, "w", newline="") as fh:
            writer = csv.DictWriter(fh, fieldnames=MISMATCH_FIELDS)
            writer.writeheader()
            writer.writerows(all_mismatches)
        print(
            f"ERROR: {len(all_mismatches)} result mismatches; see {mismatch_path}",
            file=sys.stderr,
        )
        return 1

    print(f"SUMMARY: {summary_path}")
    print(f"         {work / 'summary.txt'}")
    if args.no_validate:
        print("VALIDATION: skipped (--no-validate)")
    else:
        total = sum(len(obs) for _, obs in runs)
        print(
            f"VALIDATION: {total}/{total} results and flags match the RNE reference"
        )
    print(f"WORK: {work}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
