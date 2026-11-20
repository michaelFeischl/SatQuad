module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkGridValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact unbounded integer evaluation of dyadic affine/ReLU networks. -/

public section

namespace Autoformalization.ReLUQuadrature

namespace Layer

/-- Numerator of one affine layer when its input denominator is `2^q`. -/
@[expose] def integerEval {p n m : ℕ+} (A : Layer p n m) (q : ℕ)
    (u : Fin (n : ℕ) → ℤ) (i : Fin (m : ℕ)) : ℤ :=
  (A.bias i).val * (2 : ℤ) ^ q +
    ∑ j : Fin (n : ℕ), (A.weight i j).val * u j

/-- The literal integer affine recurrence has exactly the source's dyadic value. -/
theorem realize_div_pow {p n m : ℕ+} (A : Layer p n m) (f q : ℕ)
    (u : Fin (n : ℕ) → ℤ) (i : Fin (m : ℕ)) :
    A.realize f (fun j => (u j : ℝ) / (2 : ℝ) ^ q) i =
      (A.integerEval q u i : ℝ) / (2 : ℝ) ^ (q + f) := by
  have hq : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q two_ne_zero
  have hf : (2 : ℝ) ^ f ≠ 0 := pow_ne_zero f two_ne_zero
  simp only [realize, integerEval, Int.cast_add, Int.cast_mul, Int.cast_sum,
    Int.cast_pow, Int.cast_ofNat, pow_add, add_div, Finset.sum_div]
  congr 1
  · field_simp [hq, hf]
  · apply Finset.sum_congr rfl
    intro j _
    field_simp [hq, hf]

end Layer

/-- Positive dyadic scaling commutes with exact integer ReLU. -/
theorem max_zero_int_div_pow (u : ℤ) (q : ℕ) :
    max 0 ((u : ℝ) / (2 : ℝ) ^ q) =
      ((max 0 u : ℤ) : ℝ) / (2 : ℝ) ^ q := by
  have hq : 0 ≤ (2 : ℝ) ^ q := pow_nonneg zero_le_two q
  simpa only [zero_div, Int.cast_max, Int.cast_zero] using
    max_div_div_right hq (0 : ℝ) (u : ℝ)

namespace Layers

/-- Exact integer forward evaluation; only hidden layers apply integer ReLU. -/
@[expose] def integerEval {p n : ℕ+} (f : ℕ) :
    Layers p n → ℕ → (Fin (n : ℕ) → ℤ) → ℤ
  | .output A, q, u => A.integerEval q u 0
  | .hidden _ A tail, q, u =>
      tail.integerEval f (q + f) (fun i => max 0 (A.integerEval q u i))

/-- Each affine layer increases the denominator exponent by exactly `f`. -/
theorem realize_div_pow {p n : ℕ+} (layers : Layers p n) (f q : ℕ)
    (u : Fin (n : ℕ) → ℤ) :
    layers.realize f (fun i => (u i : ℝ) / (2 : ℝ) ^ q) =
      (layers.integerEval f q u : ℝ) / (2 : ℝ) ^ (q + layers.depth * f) := by
  induction layers generalizing q with
  | output A =>
      simpa only [realize, integerEval, depth, Nat.one_mul] using
        A.realize_div_pow f q u 0
  | hidden width A tail ih =>
      simp only [realize, integerEval, depth]
      simp_rw [Layer.realize_div_pow, max_zero_int_div_pow]
      rw [ih]
      congr 2
      ring

end Layers

namespace Network

/-- Exact unbounded integer output numerator for a dyadic input grid point. -/
@[expose] def gridNumerator (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) : ℤ :=
  Φ.layers.integerEval Φ.f.val m (fun _ => (j.val : ℤ))

/-- The grid value is the simulated integer divided by the exact final denominator. -/
theorem gridValue_eq_gridNumerator (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) :
    Φ.gridValue m j =
      (Φ.gridNumerator m j : ℝ) / (2 : ℝ) ^ (m + Φ.depth * Φ.f.val) := by
  simpa only [gridValue, realize, gridNumerator, depth, Int.cast_natCast] using
    Φ.layers.realize_div_pow Φ.f.val m (fun _ => (j.val : ℤ))

end Network

end Autoformalization.ReLUQuadrature
