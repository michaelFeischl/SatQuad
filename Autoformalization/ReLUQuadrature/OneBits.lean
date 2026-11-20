module

public import Autoformalization.ReLUQuadrature.SignedWords

/-! The exact MSB-first residue word used by the existing literal-one constant circuit. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- Every nonempty residue word for integer one has unsigned value one, including width one. -/
theorem bitsValue_signedBits_one (B : ℕ) (hB : 0 < B) : bitsValue (signedBits B 1) = 1 := by
  rw [bitsValue_signedBits]
  have hp : (1 : ℤ) < 2^B := by exact_mod_cast Nat.one_lt_pow (by omega : B ≠ 0) (by decide : 1 < (2 : ℕ))
  rw [Int.emod_eq_of_lt (by decide) hp]
  rfl

/-- Literal one has only its final (least significant) source bit set. No signed-range premise is needed. -/
theorem signedBits_one (B : ℕ) (i : Fin B) : signedBits B 1 i = decide (i.val+1=B) := by
  have hi := i.isLt
  rw [← bitsValue_digit (signedBits B 1) i, bitsValue_signedBits_one B (by omega)]
  by_cases hlast : i.val+1=B
  · have he : B-1-i.val=0 := by omega
    simp [he, hlast]
  · have he : B-1-i.val ≠ 0 := by omega
    have hp : 1 < (2 : ℕ)^(B-1-i.val) := Nat.one_lt_pow he (by decide)
    simp [Nat.div_eq_of_lt hp, hlast]

end Autoformalization.ReLUQuadrature
