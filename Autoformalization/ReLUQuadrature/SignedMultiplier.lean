module

public import Autoformalization.ReLUQuadrature.ConstantMultiplier
public import Autoformalization.ReLUQuadrature.WordNegation
import Mathlib.Tactic.Ring

/-! Signed coefficient multiplication by actual modular word circuits. -/

public section
namespace Autoformalization.ReLUQuadrature.BooleanCircuit

theorem wordToBitVec_constantMultiplier (B a : ℕ) (input : Fin B → Bool) :
    wordToBitVec ((constantMultiplier B a.bits).eval input) =
      BitVec.ofNat B a * wordToBitVec input := by
  apply BitVec.eq_of_toNat_eq
  rw [wordToBitVec_toNat, constantMultiplier_bits_value, BitVec.toNat_mul,
    BitVec.toNat_ofNat, wordToBitVec_toNat, Nat.mod_mul_mod]

/-- Compile the coefficient magnitude, then negate exactly when the fixed coefficient is negative. -/
@[expose] def signedMultiplier (B : ℕ) (a : ℤ) : BooleanCircuit B B :=
  if a < 0 then (negateWord B).compose (constantMultiplier B a.natAbs.bits)
  else constantMultiplier B a.natAbs.bits

/-- Exact modular multiplication for every coefficient and every input word. -/
theorem wordToBitVec_signedMultiplier (B : ℕ) (a : ℤ) (input : Fin B → Bool) :
    wordToBitVec ((signedMultiplier B a).eval input) =
      BitVec.ofInt B a * wordToBitVec input := by
  by_cases ha : a < 0
  · rw [signedMultiplier, ite_eq_left ha, eval_compose, wordToBitVec_negateWord,
      wordToBitVec_constantMultiplier, ← BitVec.neg_mul, ← BitVec.ofInt_natCast,
      ← BitVec.ofInt_neg, Int.ofNat_natAbs_of_nonpos (le_of_lt ha), neg_neg]
  · rw [signedMultiplier, ite_eq_right ha, wordToBitVec_constantMultiplier,
      ← BitVec.ofInt_natCast, Int.natAbs_of_nonneg (not_lt.mp ha)]

/-- The modular product is the signed integer product whenever that product is representable. -/
theorem signedValue_signedMultiplier (B : ℕ) (hB : 0 < B) (a : ℤ) (input : Fin B → Bool)
    (hlo : -(2 : ℤ) ^ (B - 1) ≤ a * signedValue input)
    (hhi : a * signedValue input < (2 : ℤ) ^ (B - 1)) :
    signedValue ((signedMultiplier B a).eval input) = a * signedValue input := by
  rw [signedValue, wordToBitVec_signedMultiplier]
  have he : BitVec.ofInt B a * wordToBitVec input = BitVec.ofInt B (a * signedValue input) := by
    rw [BitVec.ofInt_mul, signedValue, BitVec.ofInt_toInt]
  rw [he]
  exact BitVec.toInt_ofInt_eq_self hB hlo hhi

theorem signedMultiplier_gateCount_le (B : ℕ) (a : ℤ) :
    (signedMultiplier B a).gateCount ≤
      1 + (16 * B + 1) * a.natAbs.bits.length + (17 * B + 3) := by
  have hu := constantMultiplier_gateCount_le B a.natAbs.bits
  by_cases ha : a < 0
  · rw [signedMultiplier, ite_eq_left ha, compose_gateCount, negateWord_gateCount]
    omega
  · rw [signedMultiplier, ite_eq_right ha]
    omega

/-- Literal gate count with the source's bounded signed coefficient subtype. -/
theorem signedMultiplier_coefficient_gateCount_le {p : ℕ+} (a : Coefficient p) (B : ℕ) :
    (signedMultiplier B a.val).gateCount ≤
      1 + (16 * B + 1) * ((p : ℕ) + 1) + (17 * B + 3) := by
  have hu := constantMultiplier_coefficient_gateCount_le a B
  by_cases ha : a.val < 0
  · rw [signedMultiplier, ite_eq_left ha, compose_gateCount, negateWord_gateCount]
    omega
  · rw [signedMultiplier, ite_eq_right ha]
    omega

/-- An absolute source-format gate bound, with the signed word width positive. -/
theorem signedMultiplier_coefficient_gateCount_linear {p : ℕ+} (a : Coefficient p)
    (B : ℕ) (hB : 0 < B) : (signedMultiplier B a.val).gateCount ≤ 55 * (B * (p : ℕ)) := by
  have hp : 0 < (p : ℕ) := p.pos
  have hBp : B ≤ B * (p : ℕ) := Nat.le_mul_of_pos_right B hp
  have hpB : (p : ℕ) ≤ B * (p : ℕ) := Nat.le_mul_of_pos_left p hB
  have hprod : 1 ≤ B * (p : ℕ) := Nat.mul_pos hB hp
  calc
    _ ≤ 1 + (16 * B + 1) * ((p : ℕ) + 1) + (17 * B + 3) :=
      signedMultiplier_coefficient_gateCount_le a B
    _ = 16 * (B * (p : ℕ)) + 33 * B + (p : ℕ) + 5 := by ring
    _ ≤ 55 * (B * (p : ℕ)) := by omega

end Autoformalization.ReLUQuadrature.BooleanCircuit
