"""Discover the FMul versions that exist in the repository.

The scripts used to carry separate hard-coded version lists.  This module is
the single place that decides which versions are available, so adding a new
`FMulVn.scala` (or regenerating fudian/hardfloat) is enough for all scripts to
see it.
"""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FMUL_SRC = ROOT / "fpu" / "src" / "fpu"
FUDIAN_SV = ROOT / "third_party" / "fudian" / "generated" / "sv"
HARDFLOAT_SV = ROOT / "third_party" / "hardfloat" / "generated" / "sv"
CVFPU_RTL = ROOT / "third_party" / "cvfpu" / "rtl" / "cvfpu_fmul.sv"


def version_key(version: str):
    """Sort v1, v2, ... numerically and put fudian last."""
    m = re.fullmatch(r"v(\d+)(.*)", version)
    if m:
        return (0, int(m.group(1)), m.group(2))
    if version == "fudian":
        return (2, 0, version)
    if version == "hardfloat":
        return (2, 1, version)
    if version == "cvfpu":
        return (2, 2, version)
    return (1, 0, version)


def discover_fmul_versions() -> list[str]:
    """Return vN for every FMulVn.scala under fpu/src/fpu."""
    versions = []
    for path in FMUL_SRC.glob("FMulV*.scala"):
        m = re.fullmatch(r"FMulV(\d+)", path.stem)
        if m:
            versions.append(f"v{m.group(1)}")
    return sorted(set(versions), key=version_key)


def fudian_available() -> bool:
    return any(FUDIAN_SV.glob("*/FudianFMUL_*.sv"))


def hardfloat_available() -> bool:
    return any(HARDFLOAT_SV.glob("*/HardfloatFMUL_*.sv"))


def cvfpu_available() -> bool:
    return CVFPU_RTL.is_file()


def discover_versions(
    include_fudian: bool = False,
    include_hardfloat: bool = False,
    include_cvfpu: bool = False,
) -> list[str]:
    versions = discover_fmul_versions()
    if include_fudian and fudian_available():
        versions.append("fudian")
    if include_hardfloat and hardfloat_available():
        versions.append("hardfloat")
    if include_cvfpu and cvfpu_available():
        versions.append("cvfpu")
    return versions
