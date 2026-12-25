import Fpu.Format
import Fpu.FAdd.Impl.FAddV3

/-!
# FAddV3 specification

FAddV3 computes the exact signed sum of two finite nonzero operands, then
rounds its magnitude according to the selected rounding mode.  It supports
normal and subnormal operands and normal, subnormal, and zero results.
Overflow is excluded by the correctness theorem's exponent bound.

The specification works in units of the smallest subnormal quantum
`2^(eMin - mBits)`, so all finite values are integers.
-/

namespace Fpu

/-- Magnitude in units of the smallest subnormal quantum. -/
def FAddV3.magnitudeUnits (f : Format) (x : BitVec f.width) : Nat :=
  let e := (f.expField x).toNat
  let m := (f.manField x).toNat
  if e = 0 then m else (2 ^ f.mBits + m) * 2 ^ (e - 1)

/-- Signed value in units of the smallest subnormal quantum. -/
def FAddV3.signedUnits (f : Format) (x : BitVec f.width) : Int :=
  if (f.signField x).getLsbD 0 then
    -(FAddV3.magnitudeUnits f x : Int)
  else
    (FAddV3.magnitudeUnits f x : Int)

/-- Exact signed sum in units of the smallest subnormal quantum. -/
def FAddV3.exactSum (f : Format) (a b : BitVec f.width) : Int :=
  FAddV3.signedUnits f a + FAddV3.signedUnits f b

/-- Sign of an operand. -/
def FAddV3.operandSign (f : Format) (x : BitVec f.width) : Bool :=
  (f.signField x).getLsbD 0

/-- Sign of an exact cancellation: positive zero except under round-down. -/
def FAddV3.resultZeroSign (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  (FAddV3.operandSign f a != FAddV3.operandSign f b)
    && decide (rm = RoundingMode.RDN)

/-- Sign of the rounded result. -/
def FAddV3.resultSign (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  if FAddV3.exactSum f a b = 0 then FAddV3.resultZeroSign f a b rm
  else decide (FAddV3.exactSum f a b < 0)

/-- Magnitude of the exact sum. -/
def FAddV3.resultMagnitude (f : Format) (a b : BitVec f.width) : Nat :=
  (FAddV3.exactSum f a b).natAbs

/-- Rounding decision for a signed magnitude.  The guard/round/sticky bits are
relative to the magnitude; the direction modes depend on the result sign. -/
def FAddV3.roundIncrementBool (rm : RoundingMode) (sign : Bool)
    (q r u : Nat) : Bool :=
  let half := 2 ^ (u - 1)
  match rm with
  | .RNE => decide (half < r ∨ (r = half ∧ q % 2 = 1))
  | .RNA => decide (half ≤ r)
  | .RUP => !sign && decide (0 < r)
  | .RDN => sign && decide (0 < r)
  | .RTZ => false

/-- The rounding increment as an integer 0 or 1. -/
def FAddV3.roundIncrement (rm : RoundingMode) (sign : Bool)
    (q r u : Nat) : Nat :=
  if FAddV3.roundIncrementBool rm sign q r u then 1 else 0

/-- Leading-bit position used for a normal result. -/
def FAddV3.specU (f : Format) (a b : BitVec f.width) : Nat :=
  Nat.log2 (FAddV3.resultMagnitude f a b) - f.mBits

/-- Truncated normal significand. -/
def FAddV3.specQ (f : Format) (a b : BitVec f.width) : Nat :=
  FAddV3.resultMagnitude f a b / 2 ^ FAddV3.specU f a b

/-- Remainder below the truncated normal significand. -/
def FAddV3.specR (f : Format) (a b : BitVec f.width) : Nat :=
  FAddV3.resultMagnitude f a b % 2 ^ FAddV3.specU f a b

/-- Exponent field obtained by rounding a magnitude `V` with sign `sign`. -/
def FAddV3.roundExp (f : Format) (V : Nat) (sign : Bool)
    (rm : RoundingMode) : Nat :=
  if V = 0 then 0
  else if V < 2 ^ f.mBits then 0
  else
    let u := Nat.log2 V - f.mBits
    let q := V / 2 ^ u
    let r := V % 2 ^ u
    let q' := q + FAddV3.roundIncrement rm sign q r u
    u + 1 + (if q' = 2 ^ (f.mBits + 1) then 1 else 0)

/-- Significand field obtained by rounding a magnitude `V` with sign `sign`. -/
def FAddV3.roundMant (f : Format) (V : Nat) (sign : Bool)
    (rm : RoundingMode) : Nat :=
  if V = 0 then 0
  else if V < 2 ^ f.mBits then V
  else
    let u := Nat.log2 V - f.mBits
    let q := V / 2 ^ u
    let r := V % 2 ^ u
    let q' := q + FAddV3.roundIncrement rm sign q r u
    if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits

/-- Biased exponent field of the result.  Zero and subnormal results have
field zero; normal results use the rounded leading-bit position. -/
def FAddV3.specExp (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
    (FAddV3.resultSign f a b rm) rm

/-- Significand field of the result. -/
def FAddV3.specMant (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  FAddV3.roundMant f (FAddV3.resultMagnitude f a b)
    (FAddV3.resultSign f a b rm) rm

/-- The mathematical specification on raw input encodings. -/
def FAddV3.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofBool (FAddV3.resultSign f a b rm))
    (BitVec.ofNat f.eBits (FAddV3.specExp f a b rm))
    (BitVec.ofNat f.mBits (FAddV3.specMant f a b rm))

/-- The correctness statement of FAddV3, separated from its proof. -/
def FAddV3_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    f.isFiniteNonzero a →
    f.isFiniteNonzero b →
    FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 →
    FAddV3 f a b rm tm = (FAddV3.spec f a b rm, Flags.zero)

end Fpu
