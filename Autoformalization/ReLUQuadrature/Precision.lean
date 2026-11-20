module

public import Autoformalization.ReLUQuadrature.BasicBounds
public import Autoformalization.ReLUQuadrature.Semantics.NetworkChosenPrecision

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact precision-choice consequences of the source error expression. -/

public section

namespace Autoformalization.ReLUQuadrature.Network

theorem le_chosenPrecision (Φ : Network) (k : ℕ) : k ≤ Φ.chosenPrecision k := by
  unfold chosenPrecision
  omega

theorem D_le_R (Φ : Network) : Φ.D ≤ Φ.R := min_le_right _ _

theorem D_le_half_K (Φ : Network) : Φ.D ≤ Φ.K / 2 := min_le_left _ _

theorem R_div_chosenPrecision_le (Φ : Network) (k : ℕ) :
    (Φ.R : ℝ) / (2 : ℝ) ^ Φ.chosenPrecision k ≤ 1 / (2 : ℝ) ^ (k + 1) := by
  have hR : (Φ.R : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 Φ.R := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) Φ.R
  unfold chosenPrecision
  rw [pow_add]
  calc
    _ ≤ (2 : ℝ) ^ Nat.clog 2 Φ.R /
        (2 ^ (k + 1) * 2 ^ Nat.clog 2 Φ.R) :=
      div_le_div_of_nonneg_right hR (by positivity)
    _ = _ := by field_simp

theorem error_expression_eq_same_precision (Φ : Network) (k : ℕ) :
    Φ.D / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ (k + 1) =
      (Φ.D + 1 / 2) / (2 : ℝ) ^ k := by
  rw [pow_succ]
  ring

theorem error_expression_le_chosenPrecision (Φ : Network) (k : ℕ) :
    Φ.D / (2 : ℝ) ^ Φ.chosenPrecision k + 1 / (2 : ℝ) ^ (k + 1) ≤
      1 / (2 : ℝ) ^ k := by
  have hD : Φ.D / (2 : ℝ) ^ Φ.chosenPrecision k ≤ 1 / (2 : ℝ) ^ (k + 1) :=
    (div_le_div_of_nonneg_right Φ.D_le_R (by positivity)).trans
      (Φ.R_div_chosenPrecision_le k)
  calc
    Φ.D / (2 : ℝ) ^ Φ.chosenPrecision k + 1 / (2 : ℝ) ^ (k + 1) ≤
        1 / (2 : ℝ) ^ (k + 1) + 1 / (2 : ℝ) ^ (k + 1) := by linarith only [hD]
    _ = _ := by rw [pow_succ]; ring

end Autoformalization.ReLUQuadrature.Network
