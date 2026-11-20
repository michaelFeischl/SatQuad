module

public import Autoformalization.ReLUQuadrature.IntegerSimulation
public import Autoformalization.ReLUQuadrature.Quantization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact output floor as a right shift of the nonnegative dyadic numerator. -/

public section

namespace Autoformalization.ReLUQuadrature.Network

theorem gridNumerator_nonneg (Φ : Network)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (m : ℕ) (j : Fin (2 ^ m)) : 0 ≤ Φ.gridNumerator m j := by
  have h := (Φ.gridValue_mem hΦ m j).1
  rw [Φ.gridValue_eq_gridNumerator] at h
  have hp : (0 : ℝ) < 2 ^ (m + Φ.depth * Φ.f.val) := by positivity
  have hn := (le_div_iff₀ hp).mp h
  simp only [zero_mul] at hn
  exact_mod_cast hn

theorem gridNumerator_lt (Φ : Network)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (m : ℕ) (j : Fin (2 ^ m)) :
    Φ.gridNumerator m j < (2 : ℤ) ^ (m + Φ.depth * Φ.f.val) := by
  have h := (Φ.gridValue_mem hΦ m j).2
  rw [Φ.gridValue_eq_gridNumerator] at h
  have hp : (0 : ℝ) < 2 ^ (m + Φ.depth * Φ.f.val) := by positivity
  have hn := (div_lt_one hp).mp h
  exact_mod_cast hn

/-- Integer division discards exactly the low `m+Lf-k` bits, with zero output precision allowed. -/
theorem gridFloor_eq_div_gridNumerator (Φ : Network) (m k : ℕ) (hkm : k ≤ m)
    (j : Fin (2 ^ m)) :
    Φ.gridFloor m k j =
      Φ.gridNumerator m j / (2 : ℤ) ^ (m + Φ.depth * Φ.f.val - k) := by
  have hexp : m + Φ.depth * Φ.f.val = k + (m + Φ.depth * Φ.f.val - k) := by omega
  have heq : (2 : ℝ) ^ k * ((Φ.gridNumerator m j : ℝ) /
      (2 : ℝ) ^ (m + Φ.depth * Φ.f.val)) =
      (Φ.gridNumerator m j : ℝ) / (2 : ℝ) ^ (m + Φ.depth * Φ.f.val - k) := by
    conv_lhs => rw [hexp, pow_add]
    field_simp
  rw [gridFloor, Φ.gridValue_eq_gridNumerator, heq]
  have h := Int.floor_div_natCast (Φ.gridNumerator m j : ℝ)
    (2 ^ (m + Φ.depth * Φ.f.val - k))
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.floor_intCast] using h

end Autoformalization.ReLUQuadrature.Network
