module

public import Autoformalization.ReLUQuadrature.EncodingSize
public import Autoformalization.ReLUQuadrature.Semantics.EncodingBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform enlargement of the same size constant to cover the actual binary CNF encoding. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem wordLength_le_log_add_one (N : ℕ) (hN : 0 < N) :
    (wordLength N : ℝ) ≤ Real.logb 2 N + 1 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hn
  have he : ⌊Real.logb 2 (N : ℝ)⌋₊ = N.log2 := by
    simpa only [Nat.cast_ofNat, Nat.log2_eq_log_two] using Real.natFloor_logb_natCast 2 N
  simp only [wordLength, Nat.cast_add, Nat.cast_one, ← he]
  exact add_le_add (Nat.floor_le hl) le_rfl

/-- A single enlarged absolute constant covers encoding lengths uniformly over all sizes. -/
theorem exists_encoding_constant (A : ℕ) (hA : 0 < A) :
    ∃ C : ℕ, A ≤ C ∧ 0 < C ∧ ∀ (S : ℕ) (β : CountingCNF), 0 < S →
      β.numVars + β.formula.clauses.size + 1 ≤ A * S →
      (∀ clause ∈ β.formula.clauses.toList, clause.size ≤ 3) →
      β.encode.length ≤ encodingBound C S := by
  let K : ℝ := 20 * A * (Real.logb 2 A + 2)
  let C : ℕ := A + ⌈K⌉₊ + 1
  have hAC : A ≤ C := by dsimp [C]; omega
  have hCp : 0 < C := hA.trans_le hAC
  refine ⟨C, hAC, hCp, ?_⟩
  intro S β hS hsize hwidth
  let N : ℕ := β.numVars + β.formula.clauses.size + 1
  let L : ℝ := Real.logb 2 (2 + (S : ℝ))
  have hNp : 0 < N := by dsimp [N]; omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNp
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hN : (N : ℝ) ≤ (A : ℝ) * S := by exact_mod_cast hsize
  have hlogA : 0 ≤ Real.logb 2 (A : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)
  have hL : 1 ≤ L := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ 2 + S by linarith)
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlogS : Real.logb 2 (S : ℝ) ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) hSR (by linarith)
  have hlogN : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (A : ℝ) + L := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hNR hN
    rw [Real.logb_mul hAR.ne' hSR.ne'] at h
    linarith
  have hW : (wordLength N : ℝ) ≤ (Real.logb 2 (A : ℝ) + 2) * L := by
    have hw := wordLength_le_log_add_one N hNp
    have hmul := mul_nonneg hlogA (sub_nonneg.mpr hL)
    nlinarith
  have hC : K ≤ (C : ℝ) := by
    have hc := Nat.le_ceil K
    have hc' : (⌈K⌉₊ : ℝ) ≤ C := by exact_mod_cast (show ⌈K⌉₊ ≤ C by dsimp [C]; omega)
    exact hc.trans hc'
  have henc : (β.encode.length : ℝ) ≤ 20 * N * wordLength N := by
    exact_mod_cast β.encode_length_le hwidth
  have hfinal : (β.encode.length : ℝ) ≤ (C : ℝ) * S * L := by
    calc
      _ ≤ (20 : ℝ) * N * wordLength N := henc
      _ ≤ (20 * ((A : ℝ) * S)) * ((Real.logb 2 (A : ℝ) + 2) * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) hW
          (by positivity) (by positivity)
      _ = K * ((S : ℝ) * L) := by dsimp [K]; ring
      _ ≤ (C : ℝ) * ((S : ℝ) * L) := mul_le_mul_of_nonneg_right hC (mul_nonneg hSR.le (by linarith))
      _ = _ := by ring
  have hceil := hfinal.trans (Nat.le_ceil ((C : ℝ) * S * L))
  change β.encode.length ≤ ⌈(C : ℝ) * S * L⌉₊
  exact_mod_cast hceil

end Autoformalization.ReLUQuadrature
