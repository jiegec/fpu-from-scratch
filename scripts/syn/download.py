#!/usr/bin/env python3
"""Populate .cache/<tech> with the files used by synth_fmul.py.

Supported technologies:

  nangate45  Liberty, tech/macro LEF, LICENSE
  asap7      NLDM TT RVT Liberty files, tech/macro LEF, setRC.tcl

Files keep their official OpenROAD-flow-scripts names.  Compressed ASAP7
Liberty files are also decompressed to .lib because Yosys/ABC and Design
Compiler read plain Liberty.

For the DC backend the script generates NangateOpenCellLibrary.db (or the
ASAP7 TT .db files) with lc_shell:

  read_lib <library>.lib
  write_lib -format db <library>

If lc_shell is not available it falls back to dc_shell with
`enable_write_lib_mode`.  If neither can convert Liberty, OpenROAD still works;
use --db to copy existing .db files or pass --dc-lib in synth_fmul.py.

Examples:

  python3 scripts/syn/download.py
  python3 scripts/syn/download.py --tech asap7
  python3 scripts/syn/download.py --tech all --force
  python3 scripts/syn/download.py --tech asap7 --db /path/to/asap7_dbs
  proxychains4 -q python3 scripts/syn/download.py --tech asap7
"""

import argparse
import gzip
import os
import re
import shutil
import subprocess
import sys
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
DEFAULT_CACHE = os.path.join(ROOT, ".cache")

ORFS = ("https://raw.githubusercontent.com/The-OpenROAD-Project/"
        "OpenROAD-flow-scripts/master/flow/platforms")
NG = f"{ORFS}/nangate45"
ASAP7 = f"{ORFS}/asap7"

TECHS = {
    "nangate45": {
        "files": {
            "NangateOpenCellLibrary_typical.lib":
                f"{NG}/lib/NangateOpenCellLibrary_typical.lib",
            "NangateOpenCellLibrary.tech.lef":
                f"{NG}/lef/NangateOpenCellLibrary.tech.lef",
            "NangateOpenCellLibrary.macro.mod.lef":
                f"{NG}/lef/NangateOpenCellLibrary.macro.mod.lef",
            "LICENSE": f"{NG}/LICENSE",
        },
        "gzip": [],
        "db_libs": ["NangateOpenCellLibrary_typical.lib"],
        "checks": {
            "NangateOpenCellLibrary_typical.lib":
                (1_000_000, "NangateOpenCellLibrary"),
            "NangateOpenCellLibrary.tech.lef":
                (1_000, "FreePDK45_38x28_10R_NP_162NW_34O"),
            "NangateOpenCellLibrary.macro.mod.lef": (100_000, "MACRO"),
            "LICENSE": (100, ""),
        },
    },
    "asap7": {
        "files": {
            "asap7_tech_1x_201209.lef":
                f"{ASAP7}/lef/asap7_tech_1x_201209.lef",
            "asap7sc7p5t_28_R_1x_220121a.lef":
                f"{ASAP7}/lef/asap7sc7p5t_28_R_1x_220121a.lef",
            "asap7sc7p5t_AO_RVT_TT_nldm_211120.lib.gz":
                f"{ASAP7}/lib/NLDM/asap7sc7p5t_AO_RVT_TT_nldm_211120.lib.gz",
            "asap7sc7p5t_INVBUF_RVT_TT_nldm_220122.lib.gz":
                f"{ASAP7}/lib/NLDM/"
                "asap7sc7p5t_INVBUF_RVT_TT_nldm_220122.lib.gz",
            "asap7sc7p5t_OA_RVT_TT_nldm_211120.lib.gz":
                f"{ASAP7}/lib/NLDM/asap7sc7p5t_OA_RVT_TT_nldm_211120.lib.gz",
            "asap7sc7p5t_SEQ_RVT_TT_nldm_220123.lib":
                f"{ASAP7}/lib/NLDM/asap7sc7p5t_SEQ_RVT_TT_nldm_220123.lib",
            "asap7sc7p5t_SIMPLE_RVT_TT_nldm_211120.lib.gz":
                f"{ASAP7}/lib/NLDM/"
                "asap7sc7p5t_SIMPLE_RVT_TT_nldm_211120.lib.gz",
            "setRC.tcl": f"{ASAP7}/setRC.tcl",
        },
        "gzip": [
            "asap7sc7p5t_AO_RVT_TT_nldm_211120.lib.gz",
            "asap7sc7p5t_INVBUF_RVT_TT_nldm_220122.lib.gz",
            "asap7sc7p5t_OA_RVT_TT_nldm_211120.lib.gz",
            "asap7sc7p5t_SIMPLE_RVT_TT_nldm_211120.lib.gz",
        ],
        "db_libs": [
            "asap7sc7p5t_AO_RVT_TT_nldm_211120.lib",
            "asap7sc7p5t_INVBUF_RVT_TT_nldm_220122.lib",
            "asap7sc7p5t_OA_RVT_TT_nldm_211120.lib",
            "asap7sc7p5t_SEQ_RVT_TT_nldm_220123.lib",
            "asap7sc7p5t_SIMPLE_RVT_TT_nldm_211120.lib",
        ],
        "checks": {
            "asap7_tech_1x_201209.lef": (10_000, "VERSION"),
            "asap7sc7p5t_28_R_1x_220121a.lef": (100_000, "MACRO"),
            "asap7sc7p5t_SEQ_RVT_TT_nldm_220123.lib": (1_000_000, "DFF"),
            "setRC.tcl": (100, "set_wire_rc"),
        },
    },
}


def download(url, dest):
    tmp = dest + ".tmp"
    print(f"  {os.path.basename(dest)} <- {url}")
    errors = []
    if shutil.which("curl"):
        try:
            subprocess.run(
                ["curl", "-sSfL", "--retry", "3", "--connect-timeout", "20",
                 "--max-time", "600", "-o", tmp, url], check=True
            )
            os.replace(tmp, dest)
            return
        except Exception as exc:
            errors.append(f"curl: {exc}")
            print(f"    curl failed ({exc}); retrying with urllib")
    try:
        with urllib.request.urlopen(url, timeout=180) as src, \
                open(tmp, "wb") as out:
            shutil.copyfileobj(src, out)
        os.replace(tmp, dest)
    except Exception as exc:
        errors.append(f"urllib: {exc}")
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise RuntimeError(
            f"download failed: {url} ({'; '.join(errors)})") from exc


def verify(path, min_size, token):
    size = os.path.getsize(path)
    if size < min_size:
        raise RuntimeError(f"{path}: file is too small ({size} bytes)")
    if token:
        with open(path, errors="replace") as f:
            if token not in f.read():
                raise RuntimeError(f"{path}: missing expected token {token!r}")


def decompress(path, force=False):
    out = path[:-3]
    if os.path.exists(out) and not force:
        return out
    print(f"  {os.path.basename(out)} <- gunzip")
    with gzip.open(path, "rb") as src, open(out + ".tmp", "wb") as dst:
        shutil.copyfileobj(src, dst)
    os.replace(out + ".tmp", out)
    return out


def liberty_name(path):
    """Return the library name declared inside a Liberty file."""
    with open(path, errors="replace") as f:
        for line in f:
            m = re.match(r"\s*library\s*\(\s*([^)\s]+)\s*\)", line)
            if m:
                return m.group(1)
    return os.path.splitext(os.path.basename(path))[0]


def make_db(dest, libs, force=False):
    """Convert Liberty files to Synopsys .db with lc_shell or dc_shell."""
    names = [liberty_name(lib) for lib in libs]
    dbs = [os.path.join(dest, name + ".db") for name in names]
    if not force and all(os.path.exists(db) for db in dbs):
        print("  .db files: exist (use --force to regenerate)")
        return dbs
    lc_shell = shutil.which(os.environ.get("LC_SHELL", "lc_shell"))
    dc_shell = (None if lc_shell
                else shutil.which(os.environ.get("DC_SHELL", "dc_shell")))
    shell = lc_shell or dc_shell
    if not shell:
        print("  .db files: lc_shell/dc_shell not found, skipped")
        return []
    for lib, name, db in zip(libs, names, dbs):
        if os.path.exists(db) and not force:
            continue
        tcl = os.path.join(dest, ".make_db.tcl")
        log = os.path.join(dest, ".make_db.log")
        with open(tcl, "w") as f:
            if not lc_shell:
                f.write("enable_write_lib_mode\n")
            f.write(f"read_lib {os.path.basename(lib)}\n")
            f.write(f"write_lib -format db {name}\n")
            f.write("exit\n")
        print(f"  {os.path.basename(db)} <- "
              f"{'lc_shell' if lc_shell else 'dc_shell'} read_lib/write_lib")
        proc = None
        try:
            with open(log, "w") as f:
                proc = subprocess.run(
                    [shell, "-f", tcl], cwd=dest,
                    stdin=subprocess.DEVNULL, stdout=f,
                    stderr=subprocess.STDOUT,
                )
        except Exception as exc:
            print(f"    {os.path.basename(shell)} failed: {exc}",
                  file=sys.stderr)
        finally:
            for name in (tcl,):
                try:
                    os.unlink(name)
                except OSError:
                    pass
        if proc is None or proc.returncode != 0 or not os.path.exists(db):
            print(f"    {os.path.basename(shell)} failed:", file=sys.stderr)
            try:
                with open(log, errors="replace") as f:
                    for line in f.read().splitlines()[-8:]:
                        print(f"    {line}", file=sys.stderr)
            except OSError:
                pass
            _cleanup(dest, log)
            return []
        _cleanup(dest, log)
    return dbs


def _cleanup(dest, log):
    for name in (log, os.path.join(dest, "command.log"),
                 os.path.join(dest, "default.svf"),
                 os.path.join(dest, "lc_command.log"),
                 os.path.join(dest, "lc_output.txt")):
        try:
            os.unlink(name)
        except OSError:
            pass


def copy_db(src, dest):
    src = os.path.abspath(os.path.expanduser(src))
    if os.path.isdir(src):
        files = [os.path.join(src, name) for name in os.listdir(src)
                 if name.endswith(".db")]
    elif os.path.isfile(src):
        files = [src]
    else:
        sys.exit(f"missing .db path: {src}")
    if not files:
        sys.exit(f"no .db files in: {src}")
    for path in files:
        shutil.copy2(path, os.path.join(dest, os.path.basename(path)))
        print(f"  {os.path.basename(path)}: copied from {path}")


def setup_tech(tech, cache, force=False, db=""):
    cfg = TECHS[tech]
    dest = os.path.join(cache, tech)
    os.makedirs(dest, exist_ok=True)
    print(f"\n[{tech}] -> {dest}")
    for name, url in cfg["files"].items():
        path = os.path.join(dest, name)
        if os.path.exists(path) and not force:
            print(f"  {name}: exists (use --force to refresh)")
        else:
            download(url, path)
        verify(path, *cfg["checks"].get(name, (1, "")))
    for name in cfg["gzip"]:
        compressed = os.path.join(dest, name)
        plain = decompress(compressed, force=force)
        verify(plain, 100_000, "library")
    libs = [os.path.join(dest, name) for name in cfg["db_libs"]]
    if db:
        copy_db(db, dest)
    else:
        make_db(dest, libs, force=force)
    return dest


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--tech", choices=("nangate45", "asap7", "all"),
                    default="nangate45",
                    help="technology to download (default: nangate45)")
    ap.add_argument("--cache", default=DEFAULT_CACHE,
                    help=f"cache root (default: {DEFAULT_CACHE})")
    ap.add_argument("--db", default="",
                    help="existing .db file or directory to copy instead of "
                         "running lc_shell/dc_shell")
    ap.add_argument("--force", action="store_true",
                    help="re-download and regenerate existing files")
    args = ap.parse_args()

    if args.db and args.tech == "all":
        sys.exit("--db cannot be combined with --tech all; run one tech at a time")
    cache = os.path.abspath(os.path.expanduser(args.cache))
    techs = ["nangate45", "asap7"] if args.tech == "all" else [args.tech]
    for tech in techs:
        setup_tech(tech, cache, force=args.force, db=args.db)

    print("\nnext:")
    for tech in techs:
        print(f"  python3 scripts/syn/synth_fmul.py --tech {tech} "
              "--tool openroad --jobs 4")
        dbs = sorted(name for name in os.listdir(os.path.join(cache, tech))
                     if name.endswith(".db"))
        if dbs:
            print(f"  python3 scripts/syn/synth_fmul.py --tech {tech} "
                  "--tool dc --jobs 4")
        else:
            print(f"  ({tech}: DC needs .db files; pass --db or use --dc-lib)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
