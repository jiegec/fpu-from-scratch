# Lean proof of FAddV1

This directory contains a Lean 4 formalization and proof of correctness for the
`FAddV1` floating-point adder algorithm.

Build with:

```bash
lake build
```

## Main result

`Fpu.FAddV1_correct` in `Fpu/FAddV1Correct.lean` states that the bit-accurate
model `Fpu.FAddV1` agrees with an independent exact-sum specification for all
positive normal input encodings, all formats (`eBits`, `mBits`, and padding bits
are parameters), and all results that do not overflow.  `FAddV1` rounds toward
zero and has zero exception flags, matching `FAddV1.scala`.

The specification `Fpu.FAddV1.spec` computes the exact sum as an integer number
of units of `2^(eMin - mBits)` (the smallest subnormal quantum), takes
`u = floor(log2 exactSum) - mBits`, and keeps the leading `mBits + 1` bits.  For
positive operands this is precisely round-toward-zero rounding of the exact sum.

The model includes the `roundingMode` and `tininessMode` ports of the Chisel
module, although FAddV1 ignores both.  As documented for FAddV1, exception flags
are not implemented; the theorem consequently proves the result bits and the
fact that all flags are zero.  It does not claim IEEE-754 flag raising (which
FAddV1 does not implement).

The proof is symbolic and format-parametric; it is not a bounded-model-checking
query.  The final theorem depends only on Lean's standard axioms `propext` and
`Quot.sound` (verified with `#print axioms Fpu.FAddV1_correct`).

## Layout

- `Fpu/Format.lean`: format parameters, bit-field extraction, packing.
- `Fpu/BasicLemmas.lean`: bit-vector/arithmetic lemmas shared by later
  versions (shift semantics, exponent bias, guard/round/sticky helpers).
- `Fpu/FAddV1.lean`: the bit-accurate algorithm model and the specification.
- `Fpu/FAddV1Correct.lean`: the core normalization proof and the main theorem.
