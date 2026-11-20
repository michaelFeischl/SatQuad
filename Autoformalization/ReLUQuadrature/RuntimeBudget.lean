module

public import Autoformalization.ReLUQuadrature.RuntimeBound

/-! Uniform runtime absorption with the same already chosen positive source encoding constant. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- A positive encoding coefficient dominates the unit coefficient before the final ceiling. -/
theorem encodingBound_le_mul (A C S : ℕ) (hC : 0<C) :
    encodingBound A S ≤ A*encodingBound C S := by
  let L := Real.logb 2 (2+(S : ℝ))
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S; linarith)
  have hc : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hbase : (S : ℝ)*L ≤ (C : ℝ)*S*L := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg S) hL,mul_nonneg (sub_nonneg.mpr hc)
      (mul_nonneg (Nat.cast_nonneg S) hL)]
  have hceil := Nat.le_ceil ((C : ℝ)*S*L)
  have hmul := mul_le_mul_of_nonneg_left (hbase.trans hceil) (Nat.cast_nonneg A)
  have hbound : (A : ℝ)*S*L ≤ (A*encodingBound C S : ℕ) := by
    simpa only [encodingBound,L,Nat.cast_mul,mul_assoc] using hmul
  unfold encodingBound
  exact Nat.ceil_le.mpr hbound

/-- The runtime constant is uniform and keeps the source theorem's single size/encoding constant unchanged. -/
theorem exists_linear_word_time_bound (A B C : ℕ) (hC : 0<C) :
    ∃ T : ℕ, 0<T ∧ ∀ S : ℕ, 0<S →
      A*S*wordLength (B*S) ≤ T*encodingBound C S := by
  obtain ⟨T,hT,hwork⟩ := exists_linear_word_work_bound A B
  exact ⟨T,hT,fun S hS => (hwork S hS).trans (encodingBound_le_mul T C S hC)⟩

/-- Query/output lengths are absorbed using the same actual formula encoding bound. -/
theorem runtime_with_encoded_output_le (work encoded H T : ℕ)
    (hwork : work ≤ T*H) (hencoded : encoded ≤ H) :
    work+2*encoded ≤ (T+2)*H := by
  nlinarith only [hwork,hencoded]

end Autoformalization.ReLUQuadrature
