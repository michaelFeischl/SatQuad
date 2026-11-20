module

public import Autoformalization.ReLUQuadrature.SignedWords

/-! Exact source integer bits from sign/magnitude, without constructing a large power-of-two integer. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- Source words and standard low-bit projection differ only by their index direction. -/
theorem signedBits_eq_getLsbD (B : ℕ) (z : ℤ) (i : Fin B) :
    signedBits B z i=(BitVec.ofInt B z).getLsbD (B-1-i.val) := by
  rw [signedBits,bitsEquivFin_symm_apply]
  simp [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,Bool.beq_eq_decide_eq]

theorem signedBits_natCast (B a : ℕ) (i : Fin B) :
    signedBits B (a : ℤ) i=a.testBit (B-1-i.val) := by
  rw [signedBits_eq_getLsbD,BitVec.ofInt_natCast,BitVec.getLsbD_ofNat]
  simp [show B-1-i.val<B by omega]

/-- Negative-successor encoding complements ordinary magnitude digits, including leading bits. -/
theorem signedBits_negSucc (B a : ℕ) (i : Fin B) :
    signedBits B (Int.negSucc a) i= !(a.testBit (B-1-i.val)) := by
  rw [signedBits_eq_getLsbD,BitVec.ofInt_negSucc_eq_not_ofNat,BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat]
  simp [show B-1-i.val<B by omega]

/-- The exact source sign/magnitude pair determines all bits by a single predecessor and optional complement. -/
theorem signedBits_sign_magnitude (B : ℕ) (z : ℤ) (i : Fin B) :
    signedBits B z i=
      if z<0 then !((z.natAbs-1).testBit (B-1-i.val))
      else z.natAbs.testBit (B-1-i.val) := by
  cases z with
  | ofNat a =>
    have ha : ¬(a : ℤ)<0 := not_lt.mpr (Int.natCast_nonneg a)
    simpa only [Int.ofNat_eq_natCast,ha,ite_false,Int.natAbs_natCast] using signedBits_natCast B a i
  | negSucc a => simpa using signedBits_negSucc B a i

/-- Multiplication by a source dyadic scale is a finite left shift on the same residue. -/
theorem ofInt_mul_two_pow (B : ℕ) (z : ℤ) (q : ℕ) :
    BitVec.ofInt B (z*(2 : ℤ)^q)=(BitVec.ofInt B z) <<< q := by
  rw [BitVec.ofInt_mul,BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  have he : (2 : ℤ)^q=Int.ofNat (2^q) := by simp
  rw [he,Int.ofNat_eq_natCast,BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp

/-- Low q bits are exactly zero, and higher bits are unchanged source integer digits. -/
theorem signedBits_mul_two_pow (B : ℕ) (z : ℤ) (q : ℕ) (i : Fin B) :
    signedBits B (z*(2 : ℤ)^q) i=
      if B-1-i.val<q then false else
        (BitVec.ofInt B z).getLsbD (B-1-i.val-q) := by
  rw [signedBits_eq_getLsbD,ofInt_mul_two_pow,BitVec.getLsbD_shiftLeft]
  have hi : B-1-i.val<B := by omega
  by_cases hq : B-1-i.val<q <;> simp [hi,hq]

/-- Low-bit form of the same source sign/magnitude identity. -/
theorem getLsbD_ofInt_sign_magnitude (B : ℕ) (z : ℤ) (j : ℕ) (hj : j<B) :
    (BitVec.ofInt B z).getLsbD j=
      if z<0 then !((z.natAbs-1).testBit j) else z.natAbs.testBit j := by
  let i : Fin B := ⟨B-1-j,by omega⟩
  have he : B-1-i.val=j := by dsimp [i]; omega
  have h := signedBits_eq_getLsbD B z i
  rw [he] at h
  rw [←h,signedBits_sign_magnitude,he]

/-- A source shifted coefficient can be generated using only magnitude shifts and a Boolean complement. -/
theorem signedBits_shifted_sign_magnitude (B : ℕ) (z : ℤ) (q : ℕ) (i : Fin B) :
    signedBits B (z*(2 : ℤ)^q) i=
      if B-1-i.val<q then false else
        if z<0 then !((z.natAbs-1).testBit (B-1-i.val-q))
        else z.natAbs.testBit (B-1-i.val-q) := by
  rw [signedBits_mul_two_pow]
  split
  · rfl
  · exact getLsbD_ofInt_sign_magnitude B z _ (by omega)

end Autoformalization.ReLUQuadrature
