import Fpu.Format
import Fpu.FMul.Impl.FMulV1

/-!
# FMulV1 specification

The mathematical behavior expected of FMulV1: normal operands of either
sign, a normal result, rounding toward zero by truncation, and no raised
exception flags.

For two normal operands the exact product is
`M * 2^(E - 2*mBits)`, where `M` is the product of the two restored
significands and `E` is the sum of the unbiased exponents.  Since `M` has
`2*mBits + 1` or `2*mBits + 2` bits, truncation keeps the leading
`mBits + 1` bits and the result exponent is `E + floor(log2 M) - 2*mBits`.
-/

namespace Fpu

/-- The exact product of the restored significands. -/
def FMulV1.exactProdXY (f : Format) (ma mb : BitVec f.mBits) : Nat :=
  (2 ^ f.mBits + ma.toNat) * (2 ^ f.mBits + mb.toNat)

/-- The exact product of the restored significands of two raw encodings. -/
def FMulV1.exactProd (f : Format) (a b : BitVec f.width) : Nat :=
  FMulV1.exactProdXY f (f.manField a) (f.manField b)

/-- The biased exponent field of the truncated product of two normal
operands, as a natural number.  The operand fields are in the normal range,
so this is the winner's exponent field whenever the result is normal. -/
def FMulV1.specExpXY (f : Format) (ea eb : BitVec f.eBits)
    (ma mb : BitVec f.mBits) : Nat :=
  ea.toNat + eb.toNat + (Nat.log2 (FMulV1.exactProdXY f ma mb) - 2 * f.mBits)
    - f.bias

/-- The truncated significand field of the product, without the implicit
leading one. -/
def FMulV1.specMantXY (f : Format) (ma mb : BitVec f.mBits) : Nat :=
  FMulV1.exactProdXY f ma mb / 2 ^ (Nat.log2 (FMulV1.exactProdXY f ma mb) - f.mBits)
    - 2 ^ f.mBits

/-- The biased exponent field of the result for raw encodings. -/
def FMulV1.specExp (f : Format) (a b : BitVec f.width) : Nat :=
  FMulV1.specExpXY f (f.expField a) (f.expField b)
    (f.manField a) (f.manField b)

/-- The significand field of the result for raw encodings. -/
def FMulV1.specMant (f : Format) (a b : BitVec f.width) : Nat :=
  FMulV1.specMantXY f (f.manField a) (f.manField b)

/-- The sign of the result is the exclusive-or of the operand signs. -/
def FMulV1.specSign (f : Format) (a b : BitVec f.width) : Bool :=
  (f.signField a).getLsbD 0 != (f.signField b).getLsbD 0

/-- The specification: truncate the exact product toward zero to a normal
result. -/
def FMulV1.spec (f : Format) (a b : BitVec f.width) : BitVec f.width :=
  f.pack (BitVec.ofBool (FMulV1.specSign f a b))
    (BitVec.ofNat f.eBits (FMulV1.specExp f a b))
    (BitVec.ofNat f.mBits (FMulV1.specMant f a b))

/-- The correctness statement of FMulV1, separated from its proof. -/
def FMulV1_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    f.isNormal a →
    f.isNormal b →
    1 ≤ FMulV1.specExp f a b →
    FMulV1.specExp f a b ≤ 2 ^ f.eBits - 2 →
    FMulV1 f a b rm tm = (FMulV1.spec f a b, Flags.zero)

end Fpu
