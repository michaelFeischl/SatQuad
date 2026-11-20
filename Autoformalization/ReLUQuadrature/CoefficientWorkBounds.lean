module

public import Autoformalization.ReLUQuadrature.NetworkInputSize
public import Autoformalization.ReLUQuadrature.EncodingSize
import Mathlib.Tactic.Linarith

/-! Actual coefficient word lengths and primitive loop costs within the source precision budget. -/

public section
namespace Autoformalization.ReLUQuadrature

theorem Coefficient.natAbs_le_pow {p : ℕ+} (a : Coefficient p) : a.val.natAbs≤2^(p : ℕ) := by
  have h : (a.val.natAbs : ℤ)≤(2 : ℤ)^(p : ℕ) := by
    simpa only [Int.natCast_natAbs] using a.property
  exact_mod_cast h

/-- The inclusive endpoint magnitude2^p needs p+1 bits and is retained. -/
theorem Coefficient.wordLength_natAbs_le {p : ℕ+} (a : Coefficient p) :
    wordLength a.val.natAbs≤(p : ℕ)+1 := by
  have h := wordLength_mono a.natAbs_le_pow
  simpa only [wordLength,Nat.log2_two_pow] using h

theorem Coefficient.bits_length_le {p : ℕ+} (a : Coefficient p) :
    a.val.natAbs.bits.length≤(p : ℕ)+1 :=
  (bits_length_le_wordLength_of_le (Nat.le_refl _)).trans a.wordLength_natAbs_le

/-- A primitive's actual coefficient-word work is absorbed by B*p and address length. -/
theorem coefficient_word_work_le {p : ℕ+} (a : Coefficient p) (B cap : ℕ) (hB : 0<B) :
    (B+1)*(wordLength cap+wordLength a.val.natAbs)≤6*(B*(p : ℕ))*wordLength cap := by
  have hp := p.pos
  have hW := wordLength_pos cap
  have ha := a.wordLength_natAbs_le
  have hP : (p : ℕ)≤(p : ℕ)*wordLength cap := Nat.le_mul_of_pos_right p hW
  have hQ : wordLength cap≤(p : ℕ)*wordLength cap := Nat.le_mul_of_pos_left _ hp
  have hsum : wordLength cap+wordLength a.val.natAbs≤3*((p : ℕ)*wordLength cap) := by omega
  have h := Nat.mul_le_mul (show B+1≤2*B by omega) hsum
  nlinarith only [h]

/-- The quadratic magnitude scan is small compared with B*p whenever the source width dominates p. -/
theorem coefficient_magnitude_work_le {p : ℕ+} (a : Coefficient p) (B cap : ℕ) (hpB : (p : ℕ)≤B) :
    wordLength a.val.natAbs^2+(a.val.natAbs.bits.length+1)*wordLength cap≤
      7*(B*(p : ℕ))*wordLength cap := by
  have hp := p.pos
  have hB : 0<B := hp.trans_le hpB
  have hW := wordLength_pos cap
  have ha := a.wordLength_natAbs_le
  have hb := a.bits_length_le
  have hsq : wordLength a.val.natAbs^2≤4*(B*(p : ℕ)) := by
    have h1 : wordLength a.val.natAbs≤2*(p : ℕ) := by omega
    have hs := Nat.mul_le_mul h1 h1
    have hb := Nat.mul_le_mul_right (p : ℕ) hpB
    nlinarith only [hs,hb]
  have hBP := Nat.le_mul_of_pos_right (B*(p : ℕ)) hW
  have hP : (p : ℕ)≤B*(p : ℕ) := Nat.le_mul_of_pos_left p hB
  have hbits : a.val.natAbs.bits.length+1≤3*(B*(p : ℕ)) := by omega
  have hscaled := Nat.mul_le_mul_right (wordLength cap) hbits
  nlinarith only [hsq,hBP,hscaled]

end Autoformalization.ReLUQuadrature
