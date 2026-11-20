module

public import Autoformalization.ReLUQuadrature.Lipschitz
public import Autoformalization.ReLUQuadrature.Semantics.NetworkIntegral

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Left-endpoint integration error with the exact network Lipschitz constant. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem integral_sub_left_le_of_lipschitz {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {a b : ℝ} (hab : a ≤ b) :
    |(∫ x in a..b, f x) - (b - a) * f a| ≤ (K : ℝ) * (b - a) ^ 2 / 2 := by
  have hi : IntervalIntegrable f MeasureTheory.volume a b :=
    hf.continuous.intervalIntegrable a b
  have hid : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume a b :=
    continuous_id.intervalIntegrable a b
  have hc : IntervalIntegrable (fun _ : ℝ => a) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  have hbnd : IntervalIntegrable (fun x : ℝ => (K : ℝ) * (x - a))
      MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := fun x => f x - f a)
      hab (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]
        have hh := hf.dist_le_mul x a
        simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)] using hh) hbnd
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub hi
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hid hc, integral_id, intervalIntegral.integral_const,
    smul_eq_mul] at h
  convert h using 1; ring

/-- The uniform left-endpoint rule on the unit interval has error at most K/(2n). -/
theorem integral_sub_uniform_sum_le {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (n : ℕ) (hn : 0 < n) :
    |(∫ x in (0 : ℝ)..1, f x) -
      (∑ j ∈ Finset.range n, f ((j : ℝ) / n)) / n| ≤ (K : ℝ) / (2 * n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hint : ∀ j < n, IntervalIntegrable f MeasureTheory.volume
      ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n) :=
    fun _ _ => hf.continuous.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [Nat.cast_zero, zero_div, div_self hne] at hsum
  have hwidth (j : ℕ) : (((j + 1 : ℕ) : ℝ) / n) - (j : ℝ) / n = 1 / n := by
    push_cast
    ring
  have hcell (j : ℕ) :
      |(∫ x in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), f x) -
        f ((j : ℝ) / n) / n| ≤ (K : ℝ) * (1 / n) ^ 2 / 2 := by
    have hab : (j : ℝ) / n ≤ ((j + 1 : ℕ) : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ hnR.le
      exact_mod_cast Nat.le_succ j
    have h := integral_sub_left_le_of_lipschitz hf hab
    rw [hwidth] at h
    simpa only [one_div_mul_eq_div] using h
  rw [← hsum, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        |(∫ x in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), f x) -
          f ((j : ℝ) / n) / n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, (K : ℝ) * (1 / n) ^ 2 / 2 :=
      Finset.sum_le_sum fun j _ => hcell j
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

namespace Network

theorem intervalIntegrable_realize (Φ : Network) (a b : ℝ) :
    IntervalIntegrable Φ.realize MeasureTheory.volume a b :=
  Φ.continuous_realize.intervalIntegrable a b

theorem integral_sub_left_le (Φ : Network) {a b : ℝ} (hab : a ≤ b) :
    |(∫ x in a..b, Φ.realize x) - (b - a) * Φ.realize a| ≤
      Φ.K * (b - a) ^ 2 / 2 :=
  integral_sub_left_le_of_lipschitz Φ.lipschitz_realize hab

/-- The Lipschitz branch of the paper's left-endpoint quadrature estimate. -/
theorem integral_sub_gridMean_le (Φ : Network) (m : ℕ) :
    |Φ.integral - (∑ j : Fin (2 ^ m), Φ.gridValue m j) / (2 : ℝ) ^ m| ≤
      (Φ.K / 2) / (2 : ℝ) ^ m := by
  have h := integral_sub_uniform_sum_le Φ.lipschitz_realize (2 ^ m) (by positivity)
  change |(∫ x in (0 : ℝ)..1, Φ.realize x) -
    (∑ j ∈ Finset.range (2 ^ m), Φ.realize ((j : ℝ) / (2 ^ m : ℕ))) /
      (2 ^ m : ℕ)| ≤ Φ.K / (2 * (2 ^ m : ℕ)) at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat, ← div_div, integral, gridValue] using h

/-- The source's half-open range promise gives the closed bound at the right endpoint. -/
theorem realize_mem_Icc (Φ : Network)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Φ.realize x ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : Set.MapsTo Φ.realize (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) := hΦ
  have h := hm.closure_of_continuousOn Φ.continuous_realize.continuousOn
  rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)] at h
  exact h hx

end Network
end Autoformalization.ReLUQuadrature
