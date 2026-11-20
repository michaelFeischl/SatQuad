module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkGridFloor
public import Autoformalization.ReLUQuadrature.Semantics.Quadrature

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Grid range and midpoint quantization bounds, including zero precision. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem floor_midpoint_error (z : ℝ) :
    |((⌊z⌋ : ℤ) : ℝ) + 1 / 2 - z| ≤ 1 / 2 := by
  have hlo := Int.floor_le z
  have hhi := Int.lt_floor_add_one z
  rw [abs_le]
  constructor <;> linarith

namespace Network

theorem grid_argument_mem (m : ℕ) (j : Fin (2 ^ m)) :
    (j : ℝ) / (2 : ℝ) ^ m ∈ Set.Ico (0 : ℝ) 1 := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hp.le
  · rw [div_lt_one hp]
    exact_mod_cast j.isLt

theorem gridValue_mem (Φ : Network)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (m : ℕ) (j : Fin (2 ^ m)) : Φ.gridValue m j ∈ Set.Ico (0 : ℝ) 1 :=
  hΦ _ (grid_argument_mem m j)

theorem gridFloor_nonneg (Φ : Network)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (m k : ℕ) (j : Fin (2 ^ m)) : 0 ≤ Φ.gridFloor m k j := by
  apply Int.floor_nonneg.mpr
  exact mul_nonneg (by positivity) (Φ.gridValue_mem hΦ m j).1

theorem gridFloor_lt (Φ : Network)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (m k : ℕ) (j : Fin (2 ^ m)) : Φ.gridFloor m k j < (2 : ℤ) ^ k := by
  apply Int.floor_lt.mpr
  simp only [Int.cast_pow, Int.cast_ofNat]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (Φ.gridValue_mem hΦ m j).2 (show (0 : ℝ) < 2 ^ k by positivity)

/-- Midpoint of the output bin selected by the exact integer floor. -/
@[expose] noncomputable def binCenter (Φ : Network) (m k : ℕ) (j : Fin (2 ^ m)) : ℝ :=
  ((Φ.gridFloor m k j : ℝ) + 1 / 2) / (2 : ℝ) ^ k

theorem binCenter_error (Φ : Network) (m k : ℕ) (j : Fin (2 ^ m)) :
    |Φ.binCenter m k j - Φ.gridValue m j| ≤ 1 / (2 : ℝ) ^ (k + 1) := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have heq : Φ.binCenter m k j - Φ.gridValue m j =
      (((Φ.gridFloor m k j : ℝ) + 1 / 2) - 2 ^ k * Φ.gridValue m j) / 2 ^ k := by
    unfold binCenter
    field_simp
  rw [heq, abs_div, abs_of_pos hp]
  have h := floor_midpoint_error ((2 : ℝ) ^ k * Φ.gridValue m j)
  change |(Φ.gridFloor m k j : ℝ) + 1 / 2 - 2 ^ k * Φ.gridValue m j| ≤ 1 / 2 at h
  calc
    _ ≤ (1 / 2) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right h hp.le
    _ = _ := by rw [pow_succ]; ring

/-- Averaging midpoint quantization errors does not amplify their uniform bound. -/
theorem mean_binCenter_error (Φ : Network) (m k : ℕ) :
    |(∑ j : Fin (2 ^ m), Φ.binCenter m k j) / (2 : ℝ) ^ m -
      (∑ j : Fin (2 ^ m), Φ.gridValue m j) / (2 : ℝ) ^ m| ≤
      1 / (2 : ℝ) ^ (k + 1) := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ j : Fin (2 ^ m), |Φ.binCenter m k j - Φ.gridValue m j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (2 ^ m), 1 / (2 : ℝ) ^ (k + 1) :=
      Finset.sum_le_sum fun j _ => Φ.binCenter_error m k j
    _ = _ := by simp [mul_comm]

/-- The counting identity converts the corrected count into the mean of bin centers.
The counting identity is an explicit prerequisite of this helper, not a network premise. -/
theorem quadrature_eq_mean_binCenter_of_count (Φ : Network) (β : CountingCNF) (m k : ℕ)
    (hcount : (β.modelCount : ℤ) = ∑ j : Fin (2 ^ m), Φ.gridFloor m k j) :
    quadrature β m k = (∑ j : Fin (2 ^ m), Φ.binCenter m k j) / (2 : ℝ) ^ m := by
  have hc : (β.modelCount : ℝ) = ∑ j : Fin (2 ^ m), (Φ.gridFloor m k j : ℝ) := by
    exact_mod_cast hcount
  simp only [binCenter, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold quadrature
  rw [hc, pow_add, pow_succ]
  field_simp

end Network
end Autoformalization.ReLUQuadrature
