#!/usr/bin/env python3
"""Map synthesized timing-path cells back to RTL signal names.

The mapping is done by *value-signature matching* rather than by net names:

  1. Generate (or read) a deterministic vector set and drive both the RTL and
     the synthesized gate-level model with the same vectors.
  2. Dump one VCD value per vector for both models.
  3. Build a signature (the vector-by-vector value string) for every RTL
     signal, including individual bits of wide signals.
  4. For each cell on the DC timing path, take the cell's output net from the
     synthesized netlist, read that net's gate-level signature, and find the
     RTL signal(s) with the same signature.  Complemented matches are also
     reported because DC may invert a net.

This works even when DC has flattened/renamed all internal nets.

Example:
    python3 scripts/sim/map_timing_path.py \
      --report <synth-dir>/<TOP>Reg_report_timing_setup.txt \
      --netlist <synth-dir>/<TOP>Reg.syn.v \
      --rtl generated/sv/<format>/<TOP>.sv \
      --rtl-top <TOP> --gate-top <TOP>Reg \
      --workdir .cache/pathmap

The testbench assumes the combinational FPU wrapper interface used by this repository:
io_a, io_b, io_roundingMode, io_tininessMode, io_res, and the five io_flags_*
outputs.  The gate-level top is assumed to be the registered wrapper with a
`clk` input.
"""

from __future__ import annotations

import argparse
import random
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


# ---------------------------------------------------------------------------
# VCD parsing
# ---------------------------------------------------------------------------

def parse_vcd(path: Path):
    """Return (vars_by_id, changes_by_id).

    vars_by_id maps a VCD id to [(full_name, width), ...].
    changes_by_id maps a VCD id to [(time, value_string), ...].
    """
    vars_by_id = defaultdict(list)
    changes = defaultdict(list)
    scope: list[str] = []
    current_time = 0
    for raw in path.read_text(errors="replace").splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("$scope"):
            parts = line.split()
            if len(parts) >= 3:
                scope.append(parts[2])
        elif line.startswith("$upscope"):
            if scope:
                scope.pop()
        elif line.startswith("$var"):
            parts = line.split()
            if len(parts) >= 5:
                width = int(parts[2])
                vid = parts[3]
                name = parts[4]
                vars_by_id[vid].append((".".join(scope + [name]), width))
        elif line.startswith("b"):
            parts = line[1:].split()
            if len(parts) >= 2:
                changes[parts[1]].append((current_time, parts[0]))
        elif line[0] in "01xzXZ" and len(line) > 1:
            changes[line[1:]].append((current_time, line[0]))
        # Track time after handling $var so declarations at #0 do not matter.
        if line.startswith("#"):
            try:
                current_time = int(line[1:])
            except ValueError:
                pass
    return vars_by_id, changes


def sample_values(vals, samples, width=None, bit=None):
    """Sample a VCD change list at the given times, one character per vector."""
    times = [t for t, _ in vals]
    out = []
    j = 0
    cur = None
    for s in samples:
        while j < len(times) and times[j] <= s:
            cur = vals[j][1]
            j += 1
        if cur is None:
            out.append("x")
        elif width and width > 1:
            if set(cur) <= set("01"):
                v = cur.zfill(width)
                out.append(v[width - 1 - bit])
            else:
                out.append("x")
        else:
            out.append(cur)
    return "".join(out)


def normalize_net(name: str) -> str:
    name = name.strip()
    if name.startswith("\\"):
        name = name[1:]
    return name.rstrip()


# ---------------------------------------------------------------------------
# Netlist / report parsing
# ---------------------------------------------------------------------------

def parse_netlist(path: Path):
    """Return inst[name] = (type, {pin: net})."""
    text = path.read_text(errors="replace")
    inst = {}
    # Standard cell instances: TYPE U123 ( .A(n1), .Y(n2) );
    for m in re.finditer(
        r"([A-Za-z_][A-Za-z0-9_]*)\s+(U\d+)\s*\((.*?)\)\s*;",
        text,
        re.S,
    ):
        typ, name, pins = m.groups()
        pd = {}
        for p in re.finditer(r"\.(\w+)\(([^)]*)\)", pins):
            pd[p.group(1)] = normalize_net(p.group(2))
        inst[name] = (typ, pd)
    return inst


def parse_path_cells(report: Path):
    """Return [(cell, output_pin), ...] for the first timing path."""
    cells = []
    for line in report.read_text(errors="replace").splitlines():
        # The report contains several paths; stop after the first one.
        if cells and line.strip().startswith("data arrival time"):
            break
        m = re.match(r"\s+(U\d+)/([A-Za-z0-9_]+)\s+\(", line)
        if m:
            cells.append((m.group(1), m.group(2)))
    return cells


# ---------------------------------------------------------------------------
# Testbench generation / simulation
# ---------------------------------------------------------------------------

def write_vectors(path: Path, width: int, count: int, seed: int):
    rng = random.Random(seed)
    with path.open("w") as f:
        for _ in range(count):
            a = rng.getrandbits(width)
            b = rng.getrandbits(width)
            rm = rng.randrange(5)
            f.write(f"{a:0{width // 4}x} {b:0{width // 4}x} {rm}\n")


def tb_rtl(top: str, width: int) -> str:
    return f"""`timescale 1ns/1ps
module tb;
  reg [{width - 1}:0] a, b;
  reg [2:0] rm;
  reg tiny;
  wire [{width - 1}:0] res;
  wire fi, fd, fo, fu, fx;
  integer fd_in, fd_s, r;
  {top} dut(.io_a(a), .io_b(b), .io_roundingMode(rm),
            .io_tininessMode(tiny), .io_res(res),
            .io_flags_invalid(fi), .io_flags_divide_by_zero(fd),
            .io_flags_overflow(fo), .io_flags_underflow(fu),
            .io_flags_inexact(fx));
  initial begin
    $dumpfile("rtl.vcd");
    $dumpvars(0, tb);
    fd_s = $fopen("rtl_samples.txt", "w");
    fd_in = $fopen("vec.hex", "r");
    tiny = 1'b1;
    while (!$feof(fd_in)) begin
      r = $fscanf(fd_in, "%h %h %d\\n", a, b, rm);
      if (r == 3) begin
        #1;
        $fdisplay(fd_s, "%0d", $time);
        #1;
      end
    end
    $fclose(fd_in);
    $fclose(fd_s);
    $finish;
  end
endmodule
"""


def tb_gate(top: str, width: int) -> str:
    return f"""`timescale 1ns/1ps
module tb;
  reg clk;
  reg [{width - 1}:0] a, b;
  reg [2:0] rm;
  reg tiny;
  wire [{width - 1}:0] res;
  wire fi, fd, fo, fu, fx;
  integer fd_in, fd_s, r;
  {top} dut(.clk(clk), .io_a(a), .io_b(b), .io_roundingMode(rm),
            .io_tininessMode(tiny), .io_res(res),
            .io_flags_invalid(fi), .io_flags_divide_by_zero(fd),
            .io_flags_overflow(fo), .io_flags_underflow(fu),
            .io_flags_inexact(fx));
  initial begin
    clk = 0; tiny = 1'b1; rm = 0;
    $dumpfile("gate.vcd");
    $dumpvars(0, tb);
    fd_s = $fopen("gate_samples.txt", "w");
    fd_in = $fopen("vec.hex", "r");
    while (!$feof(fd_in)) begin
      r = $fscanf(fd_in, "%h %h %d\\n", a, b, rm);
      if (r == 3) begin
        clk = 0;
        #1;
        clk = 1;
        #2;
        $fdisplay(fd_s, "%0d", $time);
        clk = 0;
        #1;
      end
    end
    $fclose(fd_in);
    $fclose(fd_s);
    $finish;
  end
endmodule
"""


def run(cmd, cwd: Path):
    p = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if p.returncode != 0:
        sys.stderr.write("command failed: " + " ".join(map(str, cmd)) + "\n")
        sys.stderr.write(p.stdout)
        sys.stderr.write(p.stderr)
        raise SystemExit(1)


# ---------------------------------------------------------------------------
# Mapping
# ---------------------------------------------------------------------------

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--report", required=True, type=Path)
    ap.add_argument("--netlist", required=True, type=Path)
    ap.add_argument("--rtl", required=True, type=Path, nargs="+")
    ap.add_argument("--rtl-top", required=True)
    ap.add_argument("--gate-top", required=True)
    ap.add_argument("--width", type=int, default=32)
    ap.add_argument("--vectors", type=Path,
                    help="a b rm per line; generated in workdir if omitted")
    ap.add_argument("--workdir", type=Path, default=Path(".cache/pathmap"))
    ap.add_argument("--cells", type=Path,
                    default=ROOT / ".cache/asap7/sim_cells.v")
    ap.add_argument("--count", type=int, default=400)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--time-scale", type=int, default=1000,
                    help="VCD time units per $time unit (default 1000)")
    ap.add_argument("--max-matches", type=int, default=4)
    args = ap.parse_args(argv)

    work = args.workdir.resolve()
    work.mkdir(parents=True, exist_ok=True)

    if args.vectors is None:
        write_vectors(work / "vec.hex", args.width, args.count, args.seed)
    else:
        vec = args.vectors.resolve()
        if not vec.exists():
            raise SystemExit(f"vector file not found: {vec}")
        # The testbenches read vec.hex from the work directory.
        (work / "vec.hex").write_bytes(vec.read_bytes())

    (work / "tb_rtl.sv").write_text(tb_rtl(args.rtl_top, args.width))
    (work / "tb_gate.sv").write_text(tb_gate(args.gate_top, args.width))

    rtl_files = [p.resolve() for p in args.rtl]
    run(["iverilog", "-g2012", "-o", "rtl_sim", "tb_rtl.sv",
         *map(str, rtl_files)], work)
    run(["iverilog", "-g2012", "-o", "gate_sim", "tb_gate.sv",
         str(args.netlist.resolve()), str(args.cells.resolve())], work)
    run(["./rtl_sim"], work)
    run(["./gate_sim"], work)

    rtl_vars, rtl_ch = parse_vcd(work / "rtl.vcd")
    gate_vars, gate_ch = parse_vcd(work / "gate.vcd")
    rtl_samples = [int(x) * args.time_scale for x in
                   (work / "rtl_samples.txt").read_text().split()]
    gate_samples = [int(x) * args.time_scale for x in
                    (work / "gate_samples.txt").read_text().split()]

    # Build RTL signatures.
    cands = defaultdict(list)
    for vid, decls in rtl_vars.items():
        for full, w in decls:
            if w == 1:
                sig = sample_values(rtl_ch.get(vid, []), rtl_samples)
                if sig and len(set(sig)) > 1:
                    cands[sig].append(full)
            else:
                for bit in range(w):
                    sig = sample_values(rtl_ch.get(vid, []), rtl_samples, w, bit)
                    if sig and len(set(sig)) > 1:
                        cands[sig].append(f"{full}[{bit}]")

    # Build gate-net to VCD-id mapping.  DC net names can be escaped.
    net_to_vid = {}
    for vid, decls in gate_vars.items():
        for full, _ in decls:
            if full.startswith("tb.dut."):
                net = full[len("tb.dut."):]
            elif full.startswith("dut."):
                net = full[len("dut."):]
            else:
                continue
            net_to_vid[normalize_net(net)] = vid
            net_to_vid[normalize_net(full)] = vid

    inst = parse_netlist(args.netlist)
    path = parse_path_cells(args.report)

    report_text = args.report.read_text(errors="replace")
    m_start = re.search(r"Startpoint:\s*(\S+)", report_text)
    m_end = re.search(r"Endpoint:\s*(\S+)", report_text)
    if m_start and m_end:
        print(f"path: {m_start.group(1)} -> {m_end.group(1)}")
    print(f"path cells: {len(path)}")
    print(f"{'cell':8s} {'type':28s} {'output':10s} {'ones':>4s}  matches")
    for cell, pin in path:
        if cell not in inst:
            continue
        typ, pins = inst[cell]
        out = pins.get(pin) or pins.get("Y") or pins.get("Z")
        if not out:
            continue
        net = normalize_net(out)
        vid = net_to_vid.get(net)
        if vid is None:
            # Try suffix matching for escaped/bit-select VCD names.
            for k, v in net_to_vid.items():
                if k.endswith(net):
                    vid = v
                    break
        sig = sample_values(gate_ch.get(vid, []), gate_samples) if vid else ""
        comp = "".join("1" if c == "0" else "0" if c == "1" else "x"
                       for c in sig)
        matches = cands.get(sig, [])
        inv = cands.get(comp, [])
        shown = matches[:args.max_matches]
        shown_inv = inv[:args.max_matches]
        print(f"{cell:8s} {typ:28s} {net:10s} {sig.count('1'):4d}  "
              f"{shown}" + (f"  inv={shown_inv}" if shown_inv else ""))


if __name__ == "__main__":
    main()
