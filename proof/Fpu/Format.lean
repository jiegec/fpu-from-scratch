/-!
# Binary floating-point formats

A format is described by the number of exponent bits, the number of mantissa
bits, and a number of low padding bits.  The total width is
`1 + eBits + mBits + pad`; `tf32` is the case with 13 padding bits.

The definitions in this file are deliberately low-level: they describe the
bit fields of the raw encoding and the byte-level packing operation.  They are
the reference semantics for the proofs about the hardware algorithms.
-/

namespace Fpu

/-- A binary floating-point format with a sign bit, `eBits` exponent bits,
`mBits` mantissa bits, and `pad` ignored low bits. -/
structure Format where
  eBits : Nat
  mBits : Nat
  pad : Nat
  deriving Repr, DecidableEq

namespace Format

/-- Total width of the encoding. -/
def width (f : Format) : Nat := 1 + f.eBits + f.mBits + f.pad

/-- The exponent bias, `2^(eBits-1) - 1`. -/
def bias (f : Format) : Nat := 2 ^ (f.eBits - 1) - 1

/-- Smallest unbiased exponent of a normal number. -/
def eMin (f : Format) : Int := 1 - (f.bias : Int)

/-- Largest unbiased exponent of a normal number. -/
def eMax (f : Format) : Int := (f.bias : Int)

/-- Sign bit, extracted as a one-bit vector. -/
def signField (f : Format) (x : BitVec f.width) : BitVec 1 :=
  x.extractLsb' (f.width - 1) 1

/-- Exponent field, with the padding bits skipped. -/
def expField (f : Format) (x : BitVec f.width) : BitVec f.eBits :=
  x.extractLsb' (f.mBits + f.pad) f.eBits

/-- Mantissa field, with the padding bits skipped. -/
def manField (f : Format) (x : BitVec f.width) : BitVec f.mBits :=
  x.extractLsb' f.pad f.mBits

/-- Pack sign, exponent, and mantissa into a raw encoding, zeroing the padding. -/
def pack (f : Format) (s : BitVec 1) (e : BitVec f.eBits) (m : BitVec f.mBits) :
    BitVec f.width :=
  BitVec.ofNat f.width
    (s.toNat * 2 ^ (f.eBits + f.mBits + f.pad)
      + e.toNat * 2 ^ (f.mBits + f.pad)
      + m.toNat * 2 ^ f.pad)

/-- Subtract the bias from an exponent field, in the eBits-wide
two's-complement representation. -/
def expActual (f : Format) (e : BitVec f.eBits) : BitVec f.eBits :=
  e - BitVec.ofNat f.eBits f.bias

/-- Restore the implicit leading one of a mantissa field.  The result has
width `mBits + 1` and lies in `[2^mBits, 2^(mBits+1))`. -/
def manWithOne (f : Format) (m : BitVec f.mBits) : BitVec (f.mBits + 1) :=
  BitVec.zeroExtend (f.mBits + 1) m + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- The format satisfies the side conditions used by the adder proofs. -/
def Valid (f : Format) : Prop := 2 ≤ f.eBits ∧ 1 ≤ f.mBits

/-- A positive normal encoding: sign zero and an exponent field in
`[1, 2^eBits - 2]`. -/
def isPosNormal (f : Format) (x : BitVec f.width) : Prop :=
  f.signField x = BitVec.ofNat 1 0
    ∧ 1 ≤ (f.expField x).toNat
    ∧ (f.expField x).toNat ≤ 2 ^ f.eBits - 2

/-- A normal encoding of either sign: an exponent field in
`[1, 2^eBits - 2]`. -/
def isNormal (f : Format) (x : BitVec f.width) : Prop :=
  1 ≤ (f.expField x).toNat
    ∧ (f.expField x).toNat ≤ 2 ^ f.eBits - 2

/-- A finite nonzero encoding: neither zero nor infinity nor NaN. -/
def isFiniteNonzero (f : Format) (x : BitVec f.width) : Prop :=
  (f.expField x).toNat ≠ 2 ^ f.eBits - 1
    ∧ ((f.expField x).toNat ≠ 0 ∨ (f.manField x).toNat ≠ 0)


/-- Whether the exponent and mantissa fields are both zero. -/
def isZero (f : Format) (x : BitVec f.width) : Bool :=
  decide ((f.expField x).toNat = 0) && decide ((f.manField x).toNat = 0)

/-- Whether the exponent field is all ones and the mantissa field is zero. -/
def isInf (f : Format) (x : BitVec f.width) : Bool :=
  decide ((f.expField x).toNat = 2 ^ f.eBits - 1)
    && decide ((f.manField x).toNat = 0)

/-- Whether the exponent field is all ones and the mantissa field is nonzero. -/
def isNaN (f : Format) (x : BitVec f.width) : Bool :=
  decide ((f.expField x).toNat = 2 ^ f.eBits - 1)
    && decide ((f.manField x).toNat ≠ 0)

/-- Whether the encoding is a signaling NaN: a NaN whose quiet bit is clear. -/
def isSNaN (f : Format) (x : BitVec f.width) : Bool :=
  f.isNaN x && !((f.manField x).getLsbD (f.mBits - 1))

/-- Boolean characterization of finite nonzero encodings (normal or subnormal). -/
def isFiniteNonzeroB (f : Format) (x : BitVec f.width) : Bool :=
  !(f.isZero x) && !(f.isInf x) && !(f.isNaN x)

end Format

/-- `ceil(log2 n)` for positive `n`, matching Chisel's `log2Ceil`. -/
def log2Ceil (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- IEEE-754 rounding directions used by the adder versions.  The constructor
order matches the RTL encoding (RNE = 0, RTZ = 1, RUP = 2, RDN = 3, RNA = 4). -/
inductive RoundingMode where
  | RNE
  | RTZ
  | RUP
  | RDN
  | RNA
  deriving Repr, DecidableEq

namespace RoundingMode
/-- Numeric encoding used by the RTL. -/
def toNat : RoundingMode → Nat
  | RNE => 0
  | RTZ => 1
  | RUP => 2
  | RDN => 3
  | RNA => 4
end RoundingMode

/-- Tininess-detection policy.  Addition never raises underflow, so the
adder models ignore this input. -/
inductive TininessMode where
  | before
  | after
  deriving Repr, DecidableEq

/-- Exception flags, in the IEEE-754 order used by the hardware interface. -/
structure Flags where
  invalid : Bool
  divideByZero : Bool
  overflow : Bool
  underflow : Bool
  inexact : Bool
  deriving Repr, DecidableEq

namespace Flags

/-- All exception flags clear. -/
def zero : Flags :=
  { invalid := false, divideByZero := false, overflow := false,
    underflow := false, inexact := false }

end Flags

end Fpu
