module

public import Autoformalization.ReLUQuadrature.EncodingBound
public import Autoformalization.ReLUQuadrature.MachineLoops

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorbing charged linear-word work into the literal logarithmic encoding budget. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- A uniform bound for linear many operations on words with linear-size values/addresses. -/
theorem exists_linear_word_work_bound (A B : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ S : ℕ, 0 < S →
      A*S*wordLength (B*S) ≤ encodingBound C S := by
  let K : ℝ := A * (Real.logb 2 (B+1 : ℕ) + 2)
  let C : ℕ := ⌈K⌉₊ + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro S hS
  let N := (B+1)*S
  let L := Real.logb 2 (2+(S : ℝ))
  have hNp : 0 < N := Nat.mul_pos (by omega) hS
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hBR : (0 : ℝ) < (B+1 : ℕ) := by positivity
  have hlogB : 0 ≤ Real.logb 2 (B+1 : ℕ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ B+1 by omega))
  have hL : 1 ≤ L := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ 2+S by linarith)
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlogS : Real.logb 2 (S : ℝ) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) hSR (by linarith)
  have hlogN : Real.logb 2 (N : ℝ) = Real.logb 2 (B+1 : ℕ)+Real.logb 2 (S : ℝ) := by
    simp only [N, Nat.cast_mul]
    exact Real.logb_mul hBR.ne' hSR.ne'
  have hW : (wordLength (B*S) : ℝ) ≤ (Real.logb 2 (B+1 : ℕ)+2)*L := by
    have hmono : (wordLength (B*S) : ℝ) ≤ wordLength N := by
      exact_mod_cast wordLength_mono (Nat.mul_le_mul_right S (Nat.le_succ B))
    have hw := wordLength_le_log_add_one N hNp
    rw [hlogN] at hw
    have hmul := mul_nonneg hlogB (sub_nonneg.mpr hL)
    nlinarith
  have hC : K ≤ (C : ℝ) := by
    have h := Nat.le_ceil K
    have hh : (⌈K⌉₊ : ℝ) ≤ C := by exact_mod_cast (show ⌈K⌉₊ ≤ C by dsimp [C]; omega)
    exact h.trans hh
  have hfinal : (A*S*wordLength (B*S) : ℕ) ≤ ((C : ℝ)*S*L) := by
    push_cast
    calc
      (A : ℝ)*S*wordLength (B*S) ≤ (A*S)*((Real.logb 2 (B+1 : ℕ)+2)*L) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      _ = K*((S : ℝ)*L) := by dsimp [K]; ring
      _ ≤ (C : ℝ)*((S : ℝ)*L) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = _ := by ring
  have hceil := hfinal.trans (Nat.le_ceil ((C : ℝ)*S*L))
  change A*S*wordLength (B*S) ≤ ⌈(C : ℝ)*S*L⌉₊
  exact_mod_cast hceil

end Autoformalization.ReLUQuadrature
