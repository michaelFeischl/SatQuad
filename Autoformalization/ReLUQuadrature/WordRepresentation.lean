module

public import Autoformalization.ReLUQuadrature.SignedWords

/-! Canonical signed word identities and reusable representability bounds. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem wordToBitVec_injective {B : ℕ} : Function.Injective (@wordToBitVec B) := by
  intro a b h
  apply bitsValue_injective
  simpa only [wordToBitVec_toNat] using congrArg BitVec.toNat h

theorem signedBits_signedValue {B : ℕ} (word : Fin B → Bool) :
    signedBits B (signedValue word) = word := by
  apply wordToBitVec_injective
  rw [wordToBitVec_signedBits, signedValue, BitVec.ofInt_toInt]

theorem signedValue_injective {B : ℕ} : Function.Injective (@signedValue B) := by
  intro a b h
  rw [← signedBits_signedValue a, ← signedBits_signedValue b, h]

theorem bitsValue_signedBits_of_nonneg_lt (B : ℕ) (z : ℤ)
    (hz : 0 ≤ z) (hbound : z < (2 : ℤ) ^ B) :
    bitsValue (signedBits B z) = z.toNat := by
  rw [bitsValue_signedBits, Int.emod_eq_of_lt hz hbound]

/-- Two spare bits turn an absolute power bound into the strict signed upper bound. -/
theorem signed_bounds_of_abs_le_pow (z : ℤ) (e B : ℕ)
    (hz : |z| ≤ (2 : ℤ) ^ e) (hB : e + 2 ≤ B) :
    -(2 : ℤ) ^ (B - 1) ≤ z ∧ z < (2 : ℤ) ^ (B - 1) := by
  have he : e < B - 1 := by omega
  have hp : (2 : ℤ) ^ e < (2 : ℤ) ^ (B - 1) :=
    pow_lt_pow_right₀ (by decide) he
  have hh := abs_le.mp hz
  omega

end Autoformalization.ReLUQuadrature
