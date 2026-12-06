#!/usr/bin/env bash
# Build Berkeley TestFloat + SoftFloat (already added as git submodules).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
PLATFORM="${TESTFLOAT_PLATFORM:-Linux-x86_64-GCC}"
TF_DIR="$ROOT/third_party/berkeley-testfloat-3"
SF_DIR="$ROOT/third_party/berkeley-softfloat-3"

if [ ! -f "$TF_DIR/source/testfloat_gen.c" ] || [ ! -f "$SF_DIR/source/include/softfloat.h" ]; then
  echo "initializing TestFloat submodules..."
  if command -v proxychains4 >/dev/null 2>&1; then
    proxychains4 -q git -C "$ROOT" submodule update --init --recursive
  else
    git -C "$ROOT" submodule update --init --recursive
  fi
fi

if [ ! -d "$SF_DIR/build/$PLATFORM" ] || [ ! -d "$TF_DIR/build/$PLATFORM" ]; then
  echo "unknown TestFloat platform: $PLATFORM" >&2
  exit 1
fi

JOBS="${JOBS:-$(nproc 2>/dev/null || echo 2)}"

echo "building SoftFloat ($PLATFORM)..."
make -C "$SF_DIR/build/$PLATFORM" -j"$JOBS"

echo "building TestFloat ($PLATFORM)..."
make -C "$TF_DIR/build/$PLATFORM" -j"$JOBS"

BIN="$TF_DIR/build/$PLATFORM/testfloat_gen"
if [ ! -x "$BIN" ]; then
  echo "build failed: $BIN not found" >&2
  exit 1
fi

# Keep built binaries from making the submodule appear dirty.
if GITDIR="$(git -C "$TF_DIR" rev-parse --git-dir 2>/dev/null)"; then
  for prog in testfloat testfloat_gen testfloat_ver testsoftfloat timesoftfloat; do
    pat="build/$PLATFORM/$prog"
    grep -qxF "$pat" "$GITDIR/info/exclude" 2>/dev/null ||       echo "$pat" >> "$GITDIR/info/exclude"
  done
fi

echo "testfloat_gen: $BIN"
