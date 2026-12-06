#!/usr/bin/env python3
"""Populate .cache/nangate45 with the files used by synth_fmul.py.

The Liberty/LEF files come from OpenROAD-flow-scripts and keep their official
names:

  NangateOpenCellLibrary_typical.lib
  NangateOpenCellLibrary.tech.lef
  NangateOpenCellLibrary.macro.mod.lef
  LICENSE

For the DC backend, the script also generates NangateOpenCellLibrary.db with
dc_shell:

  read_lib NangateOpenCellLibrary_typical.lib
  write_lib -format db NangateOpenCellLibrary

That requires a dc_shell with Library Compiler support.  If it is unavailable,
OpenROAD still works; pass --db to copy an existing .db or use --dc-lib in
synth_fmul.py.

Examples:

  python3 scripts/download_nangate45.py
  python3 scripts/download_nangate45.py --db /path/NangateOpenCellLibrary.db
  python3 scripts/download_nangate45.py --force

If the network needs a proxy, run it under proxychains4:

  proxychains4 -q python3 scripts/download_nangate45.py
"""

import argparse
import os
import shutil
import subprocess
import sys
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_DEST = os.path.join(ROOT, ".cache", "nangate45")

BASE = ("https://raw.githubusercontent.com/The-OpenROAD-Project/"
        "OpenROAD-flow-scripts/master/flow/platforms/nangate45")
FILES = {
    "NangateOpenCellLibrary_typical.lib":
        f"{BASE}/lib/NangateOpenCellLibrary_typical.lib",
    "NangateOpenCellLibrary.tech.lef":
        f"{BASE}/lef/NangateOpenCellLibrary.tech.lef",
    "NangateOpenCellLibrary.macro.mod.lef":
        f"{BASE}/lef/NangateOpenCellLibrary.macro.mod.lef",
    "LICENSE":
        f"{BASE}/LICENSE",
}
CHECKS = {
    "NangateOpenCellLibrary_typical.lib": (1_000_000, "NangateOpenCellLibrary"),
    "NangateOpenCellLibrary.tech.lef": (1_000, "FreePDK45_38x28_10R_NP_162NW_34O"),
    "NangateOpenCellLibrary.macro.mod.lef": (100_000, "MACRO"),
    "LICENSE": (100, ""),
}


def download(url, dest):
    tmp = dest + ".tmp"
    print(f"  {os.path.basename(dest)} <- {url}")
    errors = []
    if shutil.which("curl"):
        try:
            subprocess.run(
                ["curl", "-sSfL", "--retry", "3", "--connect-timeout", "20",
                 "--max-time", "300", "-o", tmp, url], check=True
            )
            os.replace(tmp, dest)
            return
        except Exception as exc:
            errors.append(f"curl: {exc}")
            print(f"    curl failed ({exc}); retrying with urllib")
    try:
        with urllib.request.urlopen(url, timeout=120) as src, \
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


def make_db(dest):
    """Convert the Liberty file to a Synopsys .db with dc_shell."""
    dc_shell = shutil.which(os.environ.get("DC_SHELL", "dc_shell"))
    if not dc_shell:
        print("  NangateOpenCellLibrary.db: dc_shell not found, skipped")
        return ""
    tcl = os.path.join(dest, ".make_db.tcl")
    log = os.path.join(dest, ".make_db.log")
    with open(tcl, "w") as f:
        f.write("enable_write_lib_mode\n")
        f.write("read_lib NangateOpenCellLibrary_typical.lib\n")
        f.write("write_lib -format db NangateOpenCellLibrary\n")
        f.write("exit\n")
    print("  NangateOpenCellLibrary.db <- dc_shell read_lib/write_lib")
    proc = None
    try:
        with open(log, "w") as f:
            proc = subprocess.run(
                [dc_shell, "-f", tcl], cwd=dest, stdin=subprocess.DEVNULL,
                stdout=f, stderr=subprocess.STDOUT,
            )
    except Exception as exc:
        print(f"    dc_shell failed: {exc}", file=sys.stderr)
    finally:
        try:
            os.unlink(tcl)
        except OSError:
            pass
    db = os.path.join(dest, "NangateOpenCellLibrary.db")
    if proc is not None and proc.returncode == 0 and os.path.exists(db):
        _cleanup_db_files(dest, log)
        return db
    print("    dc_shell failed:", file=sys.stderr)
    with open(log, errors="replace") as f:
        tail = f.read().splitlines()[-8:]
    for line in tail:
        print(f"    {line}", file=sys.stderr)
    _cleanup_db_files(dest, log)
    return ""


def _cleanup_db_files(dest, log):
    for name in (log, os.path.join(dest, "command.log"),
                 os.path.join(dest, "default.svf")):
        try:
            os.unlink(name)
        except OSError:
            pass


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--dest", default=DEFAULT_DEST,
                    help=f"destination directory (default: {DEFAULT_DEST})")
    ap.add_argument("--db", default="",
                    help="existing NangateOpenCellLibrary.db to copy instead "
                         "of running dc_shell")
    ap.add_argument("--force", action="store_true",
                    help="re-download files that already exist")
    args = ap.parse_args()

    dest = os.path.abspath(os.path.expanduser(args.dest))
    os.makedirs(dest, exist_ok=True)

    print(f"downloading Nangate45 into {dest}")
    for name, url in FILES.items():
        path = os.path.join(dest, name)
        if os.path.exists(path) and not args.force:
            print(f"  {name}: exists (use --force to refresh)")
        else:
            download(url, path)
        verify(path, *CHECKS[name])

    db = os.path.join(dest, "NangateOpenCellLibrary.db")
    if args.db:
        src = os.path.abspath(os.path.expanduser(args.db))
        if not os.path.exists(src):
            sys.exit(f"missing .db: {src}")
        if os.path.abspath(src) != os.path.abspath(db):
            shutil.copy2(src, db)
        print(f"  NangateOpenCellLibrary.db: copied from {src}")
    elif os.path.exists(db) and not args.force:
        print("  NangateOpenCellLibrary.db: exists "
              "(use --force to regenerate)")
    else:
        db = make_db(dest)

    print("\nfiles:")
    for name in sorted(os.listdir(dest)):
        path = os.path.join(dest, name)
        if os.path.isfile(path):
            print(f"  {os.path.getsize(path):10d}  {path}")

    print("\nnext:")
    print("  python3 scripts/synth_fmul.py --tool openroad --jobs 4")
    if db:
        print("  python3 scripts/synth_fmul.py --tool dc --jobs 4 "
              f"--dc-lib {db}")
    else:
        print("  (DC needs NangateOpenCellLibrary.db; pass --db or use "
              "--dc-lib)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
