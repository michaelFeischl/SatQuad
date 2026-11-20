module

public import Autoformalization.ReLUQuadrature.RiemannLipschitz
public import Autoformalization.ReLUQuadrature.AffineVariation
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Left-endpoint integration error controlled by total variation. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem integral_sub_left_le_variation {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (hv : BoundedVariationOn f (Set.Icc a b)) :
    |(∫ x in a..b, f x) - (b - a) * f a| ≤
      (eVariationOn f (Set.Icc a b)).toReal * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x - f a) (a := a) (b := b)
    (C := (eVariationOn f (Set.Icc a b)).toReal) (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      simpa only [Real.norm_eq_abs, Real.dist_eq] using
        hv.dist_le (show x ∈ Set.Icc a b from ⟨hx.1.le, hx.2⟩) ⟨le_rfl, hab⟩)
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hf.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const,
    smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

theorem integral_sub_uniform_sum_le_variation {f : ℝ → ℝ} (hf : Continuous f)
    (hv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) (n : ℕ) (hn : 0 < n) :
    |(∫ x in (0 : ℝ)..1, f x) -
      (∑ j ∈ Finset.range n, f ((j : ℝ) / n)) / n| ≤
      (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  let x : ℕ → ℝ := fun j => (j : ℝ) / n
  have hx : Monotone x := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) hnR.le
  have hx0 : x 0 = 0 := by simp [x]
  have hxn : x n = 1 := by simp [x, hne]
  have hwidth (j : ℕ) : x (j + 1) - x j = 1 / n := by
    dsimp [x]
    push_cast
    ring
  have hsubset (j : ℕ) (hj : j < n) : Set.Icc (x j) (x (j + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    constructor
    · exact (hx0 ▸ hx (Nat.zero_le j)).trans hz.1
    · exact hz.2.trans (hxn ▸ hx (Nat.succ_le_of_lt hj))
  have hlocal (j : ℕ) (hj : j < n) : BoundedVariationOn f (Set.Icc (x j) (x (j + 1))) :=
    hv.mono (hsubset j hj)
  have hvsum := eVariationOn.sum' f hx (n := n)
  rw [hx0, hxn] at hvsum
  have hvreal := congrArg ENNReal.toReal hvsum
  rw [ENNReal.toReal_sum (fun j hj => hlocal j (Finset.mem_range.mp hj))] at hvreal
  have hint : ∀ j < n, IntervalIntegrable f MeasureTheory.volume (x j) (x (j + 1)) :=
    fun _ _ => hf.intervalIntegrable _ _
  have hisum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hx0, hxn] at hisum
  have hcell (j : ℕ) (hj : j < n) :
      |(∫ z in x j..x (j + 1), f z) - f (x j) / n| ≤
        (eVariationOn f (Set.Icc (x j) (x (j + 1)))).toReal / n := by
    have h := integral_sub_left_le_variation hf (hx (Nat.le_succ j)) (hlocal j hj)
    rw [hwidth] at h
    simpa only [one_div_mul_eq_div, mul_one_div] using h
  change |(∫ z in (0 : ℝ)..1, f z) - (∑ j ∈ Finset.range n, f (x j)) / n| ≤ _
  rw [← hisum, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n, |(∫ z in x j..x (j + 1), f z) - f (x j) / n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n,
        (eVariationOn f (Set.Icc (x j) (x (j + 1)))).toReal / n :=
      Finset.sum_le_sum fun j hj => hcell j (Finset.mem_range.mp hj)
    _ = _ := by rw [← Finset.sum_div, hvreal]

namespace Network

theorem boundedVariationOn_realize (Φ : Network) (a b : ℝ) :
    BoundedVariationOn Φ.realize (Set.Icc a b) := by
  simpa only [Function.comp_id] using
    Φ.lipschitz_realize.comp_boundedVariationOn (BoundedVariationOn.id_Icc a b)

theorem integral_sub_gridMean_le_variation (Φ : Network) (m : ℕ) :
    |Φ.integral - (∑ j : Fin (2 ^ m), Φ.gridValue m j) / (2 : ℝ) ^ m| ≤
      (eVariationOn Φ.realize (Set.Icc (0 : ℝ) 1)).toReal / (2 : ℝ) ^ m := by
  have h := integral_sub_uniform_sum_le_variation Φ.continuous_realize
    (Φ.boundedVariationOn_realize 0 1) (2 ^ m) (by positivity)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat, integral, gridValue] using h

/-- A helper consuming an actual partition; the network partition is constructed separately. -/
theorem integral_sub_gridMean_le_of_partition (Φ : Network) (m : ℕ)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (P : AffinePartition (fun x (_ : Fin 1) => Φ.realize x) 0 1) :
    |Φ.integral - (∑ j : Fin (2 ^ m), Φ.gridValue m j) / (2 : ℝ) ^ m| ≤
      (P.numPieces : ℝ) / (2 : ℝ) ^ m := by
  have hv := P.eVariationOn_le_numPieces (fun _ hx => Φ.realize_mem_Icc hΦ hx)
  have hr : (eVariationOn Φ.realize (Set.Icc (0 : ℝ) 1)).toReal ≤ (P.numPieces : ℝ) := by
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) hv
  exact (Φ.integral_sub_gridMean_le_variation m).trans
    (div_le_div_of_nonneg_right hr (by positivity))

end Network

end Autoformalization.ReLUQuadrature
