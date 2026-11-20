module

public import Autoformalization.ReLUQuadrature.SizeBounds
public import Autoformalization.ReLUQuadrature.MachineClog
public import Autoformalization.ReLUQuadrature.ResourceBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual bit lengths of the architecture product fit the source construction budget. -/

public section
namespace Autoformalization.ReLUQuadrature

theorem wordLength_le_clog_add_one (n : ℕ) : wordLength n≤Nat.clog 2 n+1 := by
  unfold wordLength
  rw [Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_le_clog 2 n) 1

theorem clog_two_succ_le (n : ℕ) : Nat.clog 2 (n+1)≤n := by
  apply Nat.clog_le_of_le_pow
  exact n.lt_two_pow_self

namespace Network

/-- The potentially large product is represented by at most B bits; its value need not fit S. -/
theorem R_wordLength_le_B (Φ : Network) (m : ℕ) : wordLength Φ.R≤Φ.B m := by
  have h := wordLength_le_clog_add_one Φ.R
  have hc := Φ.clog_R_le
  have hp := Φ.p.pos
  unfold B
  rw [Nat.mul_add]
  omega

theorem R_wordLength_le_depth_width (Φ : Network) :
    wordLength Φ.R≤2*(Φ.depth*Φ.maxWidth) := by
  have h := wordLength_le_clog_add_one Φ.R
  have hc := Φ.clog_R_le
  have hw := Nat.mul_le_mul_left Φ.depth (clog_two_succ_le Φ.maxWidth)
  have hp := Nat.mul_pos Φ.depth_pos Φ.one_le_maxWidth
  omega

/-- Even a quadratic bit-length scan of R fits the genuine source work scale. -/
theorem R_wordLength_sq_le_scale (Φ : Network) (m : ℕ) : wordLength Φ.R^2≤2*Φ.S m := by
  have hprod := Nat.mul_le_mul Φ.R_wordLength_le_depth_width (Φ.R_wordLength_le_B m)
  have hw : Φ.maxWidth≤Φ.maxWidth^2 := by
    simpa only [pow_two] using Nat.le_mul_of_pos_right Φ.maxWidth Φ.one_le_maxWidth
  have h1 := Nat.mul_le_mul_left Φ.depth hw
  have h2 := Nat.le_mul_of_pos_right (Φ.depth*Φ.maxWidth^2) Φ.p.pos
  have h3 := Nat.mul_le_mul_right (Φ.B m) (h1.trans h2)
  change Φ.depth*Φ.maxWidth*Φ.B m≤Φ.S m at h3
  rw [pow_two]
  nlinarith only [hprod,h3]

end Network
end Autoformalization.ReLUQuadrature
