import Fpu.Format
import Fpu.FMul.Impl.FMulV3
import Fpu.FAdd.Spec.FAddV3Spec

/-!
# FMulV3 specification

The specification normalizes each finite nonzero operand to a
`(mBits + 1)`-bit significand and an unbiased exponent, multiplies those
normalized significands exactly, and rounds the exact product to a normal,
subnormal, or zero result according to the selected rounding mode.

Normalized operands are

* normal `(2^mBits + man) * 2^(exp - bias - mBits)`;
* subnormal `(man * 2^(mBits - log2 man)) * 2^(eMin - (mBits - log2 man) - mBits)`.

If the exact normalized product has exponent `k = normExpA + normExpB +
log2 M - 2*mBits`, then:

* for `k >= eMin`, the target quantum is the normal rounding position
  `2^(log2 M - mBits)`;
* for `k < eMin`, the target quantum is the smallest subnormal, so the
  exact significand product `M` is divided by `2^(mBits + eMin - E)`.

In both cases `q = M / 2^S` and `r = M % 2^S` are rounded by
`FAddV3.roundIncrement`.
-/

namespace Fpu

/-- Whether the exponent/mantissa fields describe a nonzero subnormal. -/
def FMulV3.specIsSubnormal (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : Bool :=
  decide (e.toNat = 0) && decide (m.toNat ≠ 0)

/-- Mathematical normalization of an operand significand. -/
def FMulV3.normMan (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : Nat :=
  if FMulV3.specIsSubnormal f e m then
    m.toNat * 2 ^ (f.mBits - Nat.log2 m.toNat)
  else
    2 ^ f.mBits + m.toNat

/-- Mathematical normalization of an operand exponent. -/
def FMulV3.normExp (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : Int :=
  if FMulV3.specIsSubnormal f e m then
    f.eMin - ((f.mBits - Nat.log2 m.toNat : Nat) : Int)
  else
    (e.toNat : Int) - (f.bias : Int)

/-- The exact product of the normalized significands. -/
def FMulV3.specM (f : Format) (a b : BitVec f.width) : Nat :=
  FMulV3.normMan f (f.expField a) (f.manField a)
    * FMulV3.normMan f (f.expField b) (f.manField b)

/-- The sum of the normalized operand exponents. -/
def FMulV3.specE (f : Format) (a b : BitVec f.width) : Int :=
  FMulV3.normExp f (f.expField a) (f.manField a)
    + FMulV3.normExp f (f.expField b) (f.manField b)

/-- The leading exponent of the exact normalized product. -/
def FMulV3.specK (f : Format) (a b : BitVec f.width) : Int :=
  FMulV3.specE f a b
    + ((Nat.log2 (FMulV3.specM f a b) : Int) - 2 * (f.mBits : Int))

/-- Shift from the significand product to the result rounding position. -/
def FMulV3.specS (f : Format) (a b : BitVec f.width) : Nat :=
  let l := Nat.log2 (FMulV3.specM f a b)
  let e := FMulV3.specE f a b
  if f.eMin ≤ FMulV3.specK f a b then
    l - f.mBits
  else
    ((f.mBits : Int) + f.eMin - e).toNat

/-- Truncated significand at the target quantum. -/
def FMulV3.specQ (f : Format) (a b : BitVec f.width) : Nat :=
  FMulV3.specM f a b / 2 ^ FMulV3.specS f a b

/-- Discarded remainder at the target quantum. -/
def FMulV3.specR (f : Format) (a b : BitVec f.width) : Nat :=
  FMulV3.specM f a b % 2 ^ FMulV3.specS f a b

/-- The sign of the result. -/
def FMulV3.specSign (f : Format) (a b : BitVec f.width) : Bool :=
  (f.signField a).getLsbD 0 != (f.signField b).getLsbD 0

/-- The rounded significand including the implicit leading one, before a
possible normalization carry. -/
def FMulV3.specQAfter (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  let q := FMulV3.specQ f a b
  let r := FMulV3.specR f a b
  q + FAddV3.roundIncrement rm (FMulV3.specSign f a b)
    q r (FMulV3.specS f a b)

/-- The final biased exponent field, as an integer. -/
def FMulV3.specExpInt (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Int :=
  let q' := FMulV3.specQAfter f a b rm
  if f.eMin ≤ FMulV3.specK f a b then
    FMulV3.specK f a b + (f.bias : Int)
      + (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
  else
    if q' = 2 ^ f.mBits then (1 : Int) else 0

/-- The final mantissa field. -/
def FMulV3.specMant (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  let q' := FMulV3.specQAfter f a b rm
  if f.eMin ≤ FMulV3.specK f a b then
    if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits
  else
    if q' = 2 ^ f.mBits then 0 else q'

/-- The biased exponent field of the result. -/
def FMulV3.specExp (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  (FMulV3.specExpInt f a b rm).toNat

/-- The mathematical specification for FMulV3. -/
def FMulV3.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofBool (FMulV3.specSign f a b))
    (BitVec.ofNat f.eBits (FMulV3.specExp f a b rm))
    (BitVec.ofNat f.mBits (FMulV3.specMant f a b rm))

/-- The correctness statement of FMulV3, separated from its proof. -/
def FMulV3_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid) (_hm : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    f.isFiniteNonzero a →
    f.isFiniteNonzero b →
    FMulV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 →
    FMulV3 f a b rm tm = (FMulV3.spec f a b rm, Flags.zero)

end Fpu
