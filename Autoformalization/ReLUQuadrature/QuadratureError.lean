module

public import Autoformalization.ReLUQuadrature.NetworkPartition
public import Autoformalization.ReLUQuadrature.RiemannVariation
public import Autoformalization.ReLUQuadrature.Quantization
public import Autoformalization.ReLUQuadrature.Precision

import Mathlib.Tactic.Positivity

/-! Complete analytic error bound, conditional only on the separately constructed count identity. -/

public section

namespace Autoformalization.ReLUQuadrature.Network

theorem variation_realize_le_R (Φ : Network)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1) :
    eVariationOn Φ.realize (Set.Icc (0 : ℝ) 1) ≤ (Φ.R : ENNReal) := by
  obtain ⟨P, hP⟩ := Φ.exists_unitInterval_affine_partition
  exact (P.eVariationOn_le_numPieces (fun _ hx => Φ.realize_mem_Icc hΦ hx)).trans
    (by exact_mod_cast hP)

theorem integral_sub_gridMean_le_R (Φ : Network) (m : ℕ)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1) :
    |Φ.integral - (∑ j : Fin (2 ^ m), Φ.gridValue m j) / (2 : ℝ) ^ m| ≤
      (Φ.R : ℝ) / (2 : ℝ) ^ m := by
  have hv : (eVariationOn Φ.realize (Set.Icc (0 : ℝ) 1)).toReal ≤ (Φ.R : ℝ) := by
    simpa only [ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (by simp) (Φ.variation_realize_le_R hΦ)
  exact (Φ.integral_sub_gridMean_le_variation m).trans
    (div_le_div_of_nonneg_right hv (by positivity))

theorem integral_sub_gridMean_le_D (Φ : Network) (m : ℕ)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1) :
    |Φ.integral - (∑ j : Fin (2 ^ m), Φ.gridValue m j) / (2 : ℝ) ^ m| ≤
      Φ.D / (2 : ℝ) ^ m := by
  by_cases h : Φ.K / 2 ≤ (Φ.R : ℝ)
  · rw [D, min_eq_left h]
    exact Φ.integral_sub_gridMean_le m
  · rw [D, min_eq_right (le_of_not_ge h)]
    exact Φ.integral_sub_gridMean_le_R m hΦ

/-- The actual count identity is the only link supplied by the counting construction. -/
theorem quadrature_error_of_count (Φ : Network) (β : CountingCNF) (m k : ℕ)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (hcount : (β.modelCount : ℤ) = ∑ j : Fin (2 ^ m), Φ.gridFloor m k j) :
    |quadrature β m k - Φ.integral| ≤ Φ.D / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ (k + 1) := by
  let G := (∑ j : Fin (2 ^ m), Φ.gridValue m j) / (2 : ℝ) ^ m
  have hq : |quadrature β m k - G| ≤ 1 / (2 : ℝ) ^ (k + 1) := by
    rw [Φ.quadrature_eq_mean_binCenter_of_count β m k hcount]
    exact Φ.mean_binCenter_error m k
  have hg : |G - Φ.integral| ≤ Φ.D / (2 : ℝ) ^ m := by
    rw [abs_sub_comm]
    exact Φ.integral_sub_gridMean_le_D m hΦ
  exact (abs_sub_le (quadrature β m k) G Φ.integral).trans
    (by simpa only [add_comm] using add_le_add hq hg)

theorem quadrature_error_same_precision_of_count (Φ : Network) (β : CountingCNF) (k : ℕ)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (hcount : (β.modelCount : ℤ) = ∑ j : Fin (2 ^ k), Φ.gridFloor k k j) :
    |quadrature β k k - Φ.integral| ≤ (Φ.D + 1 / 2) / (2 : ℝ) ^ k := by
  simpa only [Φ.error_expression_eq_same_precision] using Φ.quadrature_error_of_count β k k hΦ hcount

theorem quadrature_error_prescribed_precision_of_count (Φ : Network) (β : CountingCNF) (k : ℕ)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (hcount : (β.modelCount : ℤ) =
      ∑ j : Fin (2 ^ Φ.chosenPrecision k), Φ.gridFloor (Φ.chosenPrecision k) k j) :
    |quadrature β (Φ.chosenPrecision k) k - Φ.integral| ≤ 1 / (2 : ℝ) ^ k :=
  (Φ.quadrature_error_of_count β (Φ.chosenPrecision k) k hΦ hcount).trans
    (Φ.error_expression_le_chosenPrecision k)

end Autoformalization.ReLUQuadrature.Network
