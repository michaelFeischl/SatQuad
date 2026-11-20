module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkD

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Init.Omega

/-! Structural bounds for the exact finite ReLU network semantics. -/

public section

namespace Autoformalization.ReLUQuadrature

namespace Layer

/-- The maximal absolute row sum is nonnegative. -/
theorem normInf_nonneg {p n m : ℕ+} (A : Layer p n m) (f : ℕ) :
    0 ≤ A.normInf f :=
  NNReal.coe_nonneg _

end Layer

namespace Layers

variable {p n : ℕ+}

theorem K_nonneg (N : Layers p n) (f : ℕ) : 0 ≤ N.K f := by
  induction N with
  | output A => exact A.normInf_nonneg f
  | hidden width A tail ih => exact mul_nonneg (A.normInf_nonneg f) ih

theorem depth_pos (N : Layers p n) : 0 < N.depth := by
  cases N with
  | output A => exact Nat.zero_lt_one
  | hidden width A tail => exact Nat.succ_pos _

theorem one_le_depth (N : Layers p n) : 1 ≤ N.depth := N.depth_pos

theorem inputWidth_le_maxWidth (N : Layers p n) : (n : ℕ) ≤ N.maxWidth := by
  cases N with
  | output A => exact le_max_left _ _
  | hidden width A tail => exact le_max_left _ _

theorem one_le_maxWidth (N : Layers p n) : 1 ≤ N.maxWidth :=
  n.pos.trans_le N.inputWidth_le_maxWidth

theorem hiddenWidth_le_maxWidth (width : ℕ+) (A : Layer p n width)
    (tail : Layers p width) : (width : ℕ) ≤ (Layers.hidden width A tail).maxWidth :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem tail_maxWidth_le (width : ℕ+) (A : Layer p n width)
    (tail : Layers p width) : tail.maxWidth ≤ (Layers.hidden width A tail).maxWidth :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem R_pos (N : Layers p n) : 0 < N.R := by
  induction N with
  | output A => exact Nat.zero_lt_one
  | hidden width A tail ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem one_le_R (N : Layers p n) : 1 ≤ N.R := N.R_pos

/-- A width cap bounds the hidden-region product; the public bound uses the exact maximum. -/
theorem R_le_pow_of_maxWidth_le (N : Layers p n) (W : ℕ) (hW : N.maxWidth ≤ W) :
    N.R ≤ (W + 1) ^ (N.depth - 1) := by
  induction N with
  | output A => simp only [R, depth, Nat.sub_self, pow_zero, le_refl]
  | hidden width A tail ih =>
    have hw : (width : ℕ) ≤ W := (hiddenWidth_le_maxWidth width A tail).trans hW
    have ht : tail.maxWidth ≤ W := (tail_maxWidth_le width A tail).trans hW
    have hd : 1 ≤ tail.depth := tail.one_le_depth
    change ((width : ℕ) + 1) * tail.R ≤ (W + 1) ^ (tail.depth + 1 - 1)
    rw [Nat.add_sub_cancel]
    calc
      ((width : ℕ) + 1) * tail.R ≤ (W + 1) * (W + 1) ^ (tail.depth - 1) :=
        Nat.mul_le_mul (Nat.add_le_add_right hw 1) (ih ht)
      _ = (W + 1) ^ tail.depth := by
        rw [← pow_succ']
        congr 1
        omega

theorem R_le_maxWidth_pow (N : Layers p n) :
    N.R ≤ (N.maxWidth + 1) ^ (N.depth - 1) :=
  N.R_le_pow_of_maxWidth_le N.maxWidth le_rfl

end Layers

namespace Network

theorem K_nonneg (Φ : Network) : 0 ≤ Φ.K := Φ.layers.K_nonneg Φ.f.val

theorem depth_pos (Φ : Network) : 0 < Φ.depth := Φ.layers.depth_pos

theorem one_le_depth (Φ : Network) : 1 ≤ Φ.depth := Φ.layers.one_le_depth

theorem one_le_maxWidth (Φ : Network) : 1 ≤ Φ.maxWidth := Φ.layers.one_le_maxWidth

theorem R_pos (Φ : Network) : 0 < Φ.R := Φ.layers.R_pos

theorem one_le_R (Φ : Network) : 1 ≤ Φ.R := Φ.layers.one_le_R

theorem R_le_maxWidth_pow (Φ : Network) :
    Φ.R ≤ (Φ.maxWidth + 1) ^ (Φ.depth - 1) := Φ.layers.R_le_maxWidth_pow

theorem D_nonneg (Φ : Network) : 0 ≤ Φ.D :=
  le_min (div_nonneg Φ.K_nonneg zero_le_two) (Nat.cast_nonneg _)

end Network
end Autoformalization.ReLUQuadrature
