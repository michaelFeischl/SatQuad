module

public import Autoformalization.ReLUQuadrature.Precision

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Source size estimates for the prescribed grid precision. -/

public section

namespace Autoformalization.ReLUQuadrature.Network

theorem clog_R_le (Φ : Network) :
    Nat.clog 2 Φ.R ≤ Φ.depth * Nat.clog 2 (Φ.maxWidth + 1) := by
  apply Nat.clog_le_of_le_pow
  calc
    Φ.R ≤ (Φ.maxWidth + 1) ^ (Φ.depth - 1) := Φ.R_le_maxWidth_pow
    _ ≤ (Φ.maxWidth + 1) ^ Φ.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    _ ≤ (2 ^ Nat.clog 2 (Φ.maxWidth + 1)) ^ Φ.depth :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

theorem clog_width_le_log_add_one (Φ : Network) :
    (Nat.clog 2 (Φ.maxWidth + 1) : ℝ) ≤ Real.logb 2 (Φ.maxWidth + 1) + 1 := by
  have hn : 0 ≤ Real.logb 2 ((Φ.maxWidth + 1 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.le_add_left 1 Φ.maxWidth)
  have h := (Nat.ceil_lt_add_one hn).le
  have hceil : ⌈Real.logb 2 ((Φ.maxWidth + 1 : ℕ) : ℝ)⌉₊ =
      Nat.clog 2 (Φ.maxWidth + 1) := by
    simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 (Φ.maxWidth + 1)
  rw [hceil] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem B_chosenPrecision_le (Φ : Network) (k : ℕ) :
    (Φ.B (Φ.chosenPrecision k) : ℝ) ≤
      6 * (k + Φ.depth * ((Φ.p : ℕ) + Real.logb 2 (Φ.maxWidth + 1))) := by
  have hc : (Nat.clog 2 Φ.R : ℝ) ≤
      (Φ.depth : ℝ) * (Nat.clog 2 (Φ.maxWidth + 1) : ℝ) := by
    exact_mod_cast Φ.clog_R_le
  have hw := Φ.clog_width_le_log_add_one
  have hl : (1 : ℝ) ≤ Φ.depth := by exact_mod_cast Φ.one_le_depth
  have hp : (1 : ℝ) ≤ (Φ.p : ℕ) := by exact_mod_cast Φ.p.pos
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have ht : 0 ≤ Real.logb 2 (Φ.maxWidth + 1) :=
    Real.logb_nonneg (by norm_num) (by have hw := Nat.cast_nonneg (α := ℝ) Φ.maxWidth; linarith)
  have hlp : (Φ.depth : ℝ) ≤ (Φ.depth : ℝ) * (Φ.p : ℕ) := by nlinarith
  have hlt : 0 ≤ (Φ.depth : ℝ) * Real.logb 2 (Φ.maxWidth + 1) := mul_nonneg (by positivity) ht
  have hcl := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ Φ.depth by positivity)
  simp only [B, chosenPrecision, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  nlinarith

/-- One absolute constant suffices for the paper's simplified prescribed-precision bound. -/
theorem S_chosenPrecision_le (Φ : Network) (k : ℕ) :
    (Φ.S (Φ.chosenPrecision k) : ℝ) ≤
      6 * Φ.depth * Φ.maxWidth ^ 2 * (Φ.p : ℕ) *
        (k + Φ.depth * ((Φ.p : ℕ) + Real.logb 2 (Φ.maxWidth + 1))) := by
  have h := mul_le_mul_of_nonneg_left (Φ.B_chosenPrecision_le k)
    (show (0 : ℝ) ≤ Φ.depth * Φ.maxWidth ^ 2 * (Φ.p : ℕ) by positivity)
  simp only [S, Nat.cast_mul, Nat.cast_pow]
  convert h using 1; ring

end Autoformalization.ReLUQuadrature.Network
