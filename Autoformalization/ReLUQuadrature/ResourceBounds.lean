module

public import Autoformalization.ReLUQuadrature.BasicBounds
public import Autoformalization.ReLUQuadrature.Semantics.NetworkS

/-! Positive resource scales and absorption of primary input widths. -/

public section

namespace Autoformalization.ReLUQuadrature.Network

theorem m_add_two_le_B (Φ : Network) (m : ℕ) : m + 2 ≤ Φ.B m := by
  simp only [B]
  omega

theorem B_pos (Φ : Network) (m : ℕ) : 0 < Φ.B m := by
  have := Φ.m_add_two_le_B m
  omega

theorem B_le_S (Φ : Network) (m : ℕ) : Φ.B m ≤ Φ.S m := by
  have hd := Φ.depth_pos
  have hw : 0 < Φ.maxWidth := Φ.one_le_maxWidth
  have hp := Φ.p.pos
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hd (pow_pos hw _)) hp)

theorem S_pos (Φ : Network) (m : ℕ) : 0 < Φ.S m :=
  (Φ.B_pos m).trans_le (Φ.B_le_S m)

theorem m_le_S (Φ : Network) (m : ℕ) : m ≤ Φ.S m := by
  have := (Φ.m_add_two_le_B m).trans (Φ.B_le_S m)
  omega

theorem input_widths_le_two_S (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    m + k + 1 ≤ 2 * Φ.S m := by
  have := (Φ.m_add_two_le_B m).trans (Φ.B_le_S m)
  omega

end Autoformalization.ReLUQuadrature.Network
