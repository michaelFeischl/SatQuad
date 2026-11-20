module

public import Autoformalization.ReLUQuadrature.BitVectors
public import Autoformalization.ReLUQuadrature.IntegerBounds

import Init.Data.BitVec.Lemmas

/-! Exact adapters between source bit words and signed fixed-width integer arithmetic. -/

public section

namespace Autoformalization.ReLUQuadrature

/-- Interpret the source's MSB-first word as the same finite unsigned bitvector. -/
@[expose] def wordToBitVec {B : ℕ} (bits : Fin B → Bool) : BitVec B :=
  BitVec.ofFin (bitsEquivFin B bits)

/-- The signed two's-complement interpretation of a source bit word. -/
@[expose] def signedValue {B : ℕ} (bits : Fin B → Bool) : ℤ := (wordToBitVec bits).toInt

/-- Encode the residue of an integer in exactly B bits, preserving source bit order. -/
@[expose] def signedBits (B : ℕ) (z : ℤ) : Fin B → Bool :=
  (bitsEquivFin B).symm (BitVec.ofInt B z).toFin

theorem wordToBitVec_toNat {B : ℕ} (bits : Fin B → Bool) :
    (wordToBitVec bits).toNat = bitsValue bits := bitsEquivFin_val bits

theorem wordToBitVec_signedBits (B : ℕ) (z : ℤ) :
    wordToBitVec (signedBits B z) = BitVec.ofInt B z := by
  simp only [wordToBitVec, signedBits, Equiv.apply_symm_apply, BitVec.ofFin_toFin]

theorem signedValue_signedBits (B : ℕ) (hB : 0 < B) (z : ℤ)
    (hlo : -(2 : ℤ) ^ (B - 1) ≤ z) (hhi : z < (2 : ℤ) ^ (B - 1)) :
    signedValue (signedBits B z) = z := by
  rw [signedValue, wordToBitVec_signedBits]
  exact BitVec.toInt_ofInt_eq_self hB hlo hhi

theorem bitsValue_signedBits (B : ℕ) (z : ℤ) :
    bitsValue (signedBits B z) = (z % (2 : ℤ) ^ B).toNat := by
  rw [← wordToBitVec_toNat, wordToBitVec_signedBits, BitVec.toNat_ofInt]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- The proved network magnitude bound discharges the signed encoding's representability premise. -/
theorem Network.signedValue_gridNumerator (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) :
    signedValue (signedBits (Φ.B m) (Φ.gridNumerator m j)) = Φ.gridNumerator m j := by
  have hB : 0 < Φ.B m := by unfold B; omega
  exact signedValue_signedBits (Φ.B m) hB _
    (Φ.gridNumerator_signed_bounds m j).1 (Φ.gridNumerator_signed_bounds m j).2

end Autoformalization.ReLUQuadrature
