module

public import Autoformalization.ReLUQuadrature.IntegerSimulation
public import Autoformalization.ReLUQuadrature.BasicBounds
public import Autoformalization.ReLUQuadrature.Semantics.NetworkB

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! Integer magnitude and partial-sum bounds for the literal dyadic simulation. -/

public section

namespace Autoformalization.ReLUQuadrature
namespace Layer

/-- Sum of absolute summands, including bias and any subset of weighted inputs. -/
theorem integer_absSum_le {p n m : ℕ+} (A : Layer p n m)
    (q r W : ℕ) (u : Fin (n : ℕ) → ℤ) (i : Fin (m : ℕ))
    (s : Finset (Fin (n : ℕ))) (hq : q ≤ r) (hn : (n : ℕ) ≤ W)
    (hu : ∀ j, |u j| ≤ (2 : ℤ) ^ r) :
    |(A.bias i).val * (2 : ℤ) ^ q| + ∑ j ∈ s, |(A.weight i j).val * u j| ≤
      (2 : ℤ) ^ (r + (p : ℕ) + Nat.clog 2 (W + 1)) := by
  have hterm (j : Fin (n : ℕ)) :
      |(A.weight i j).val * u j| ≤ (2 : ℤ) ^ (r + (p : ℕ)) := by
    rw [abs_mul]
    calc
      |(A.weight i j).val| * |u j| ≤ (2 : ℤ) ^ (p : ℕ) * (2 : ℤ) ^ r :=
        mul_le_mul (A.weight i j).property (hu j) (abs_nonneg _) (by positivity)
      _ = (2 : ℤ) ^ (r + (p : ℕ)) := by rw [pow_add]; ring
  have hb : |(A.bias i).val * (2 : ℤ) ^ q| ≤ (2 : ℤ) ^ (r + (p : ℕ)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ q)]
    calc
      |(A.bias i).val| * (2 : ℤ) ^ q ≤ (2 : ℤ) ^ (p : ℕ) * (2 : ℤ) ^ r :=
        mul_le_mul (A.bias i).property (pow_le_pow_right₀ (by decide) hq)
          (by positivity) (by positivity)
      _ = (2 : ℤ) ^ (r + (p : ℕ)) := by rw [pow_add]; ring
  have hc : s.card ≤ W := (Finset.card_le_univ s).trans (by simpa using hn)
  have hcount : (s.card : ℤ) + 1 ≤ (2 : ℤ) ^ Nat.clog 2 (W + 1) := by
    exact_mod_cast (Nat.add_le_add_right hc 1).trans (Nat.le_pow_clog (by decide) (W + 1))
  calc
    _ ≤ (2 : ℤ) ^ (r + (p : ℕ)) + ∑ _j ∈ s, (2 : ℤ) ^ (r + (p : ℕ)) :=
      add_le_add hb (Finset.sum_le_sum fun j _ => hterm j)
    _ = ((s.card : ℤ) + 1) * (2 : ℤ) ^ (r + (p : ℕ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℤ) ^ Nat.clog 2 (W + 1) * (2 : ℤ) ^ (r + (p : ℕ)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- Every partial affine accumulation is bounded, without assuming no overflow. -/
theorem integer_partial_abs_le {p n m : ℕ+} (A : Layer p n m)
    (q r W : ℕ) (u : Fin (n : ℕ) → ℤ) (i : Fin (m : ℕ))
    (s : Finset (Fin (n : ℕ))) (hq : q ≤ r) (hn : (n : ℕ) ≤ W)
    (hu : ∀ j, |u j| ≤ (2 : ℤ) ^ r) :
    |(A.bias i).val * (2 : ℤ) ^ q + ∑ j ∈ s, (A.weight i j).val * u j| ≤
      (2 : ℤ) ^ (r + (p : ℕ) + Nat.clog 2 (W + 1)) := by
  calc
    _ ≤ |(A.bias i).val * (2 : ℤ) ^ q| +
        |∑ j ∈ s, (A.weight i j).val * u j| := abs_add_le _ _
    _ ≤ |(A.bias i).val * (2 : ℤ) ^ q| +
        ∑ j ∈ s, |(A.weight i j).val * u j| :=
      add_le_add le_rfl (Finset.abs_sum_le_sum_abs (fun j => (A.weight i j).val * u j) s)
    _ ≤ _ := A.integer_absSum_le q r W u i s hq hn hu

theorem integerEval_abs_le {p n m : ℕ+} (A : Layer p n m)
    (q r W : ℕ) (u : Fin (n : ℕ) → ℤ) (i : Fin (m : ℕ))
    (hq : q ≤ r) (hn : (n : ℕ) ≤ W) (hu : ∀ j, |u j| ≤ (2 : ℤ) ^ r) :
    |A.integerEval q u i| ≤ (2 : ℤ) ^ (r + (p : ℕ) + Nat.clog 2 (W + 1)) :=
  A.integer_partial_abs_le q r W u i Finset.univ hq hn hu

/-- A partial sum formed before adding the bias obeys the same bound. -/
theorem integer_weighted_partial_abs_le {p n m : ℕ+} (A : Layer p n m)
    (q r W : ℕ) (u : Fin (n : ℕ) → ℤ) (i : Fin (m : ℕ))
    (s : Finset (Fin (n : ℕ))) (hq : q ≤ r) (hn : (n : ℕ) ≤ W)
    (hu : ∀ j, |u j| ≤ (2 : ℤ) ^ r) :
    |∑ j ∈ s, (A.weight i j).val * u j| ≤
      (2 : ℤ) ^ (r + (p : ℕ) + Nat.clog 2 (W + 1)) := by
  calc
    _ ≤ ∑ j ∈ s, |(A.weight i j).val * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ |(A.bias i).val * (2 : ℤ) ^ q| + ∑ j ∈ s, |(A.weight i j).val * u j| :=
      le_add_of_nonneg_left (abs_nonneg _)
    _ ≤ _ := A.integer_absSum_le q r W u i s hq hn hu

end Layer

namespace Layers

/-- A separate magnitude exponent bounds the exact integer forward evaluation. -/
theorem integerEval_abs_le {p n : ℕ+} (layers : Layers p n) (f q r W : ℕ)
    (u : Fin (n : ℕ) → ℤ) (hf : f ≤ (p : ℕ)) (hq : q ≤ r)
    (hW : layers.maxWidth ≤ W) (hu : ∀ j, |u j| ≤ (2 : ℤ) ^ r) :
    |layers.integerEval f q u| ≤
      (2 : ℤ) ^ (r + layers.depth * ((p : ℕ) + Nat.clog 2 (W + 1))) := by
  induction layers generalizing q r with
  | output A =>
      simpa only [integerEval, depth, Nat.one_mul, Nat.add_assoc] using
        A.integerEval_abs_le q r W u 0 hq
          ((Layers.output A).inputWidth_le_maxWidth.trans hW) hu
  | @hidden n width A tail ih =>
      have hn : (n : ℕ) ≤ W :=
        (Layers.hidden width A tail).inputWidth_le_maxWidth.trans hW
      have ht : tail.maxWidth ≤ W := (tail_maxWidth_le width A tail).trans hW
      have hqr : q + f ≤ r + (p : ℕ) + Nat.clog 2 (W + 1) := by omega
      have hnext (i : Fin (width : ℕ)) :
          |max 0 (A.integerEval q u i)| ≤
            (2 : ℤ) ^ (r + (p : ℕ) + Nat.clog 2 (W + 1)) := by
        rw [abs_of_nonneg (le_max_left 0 _)]
        exact max_le (by positivity)
          ((le_abs_self _).trans (A.integerEval_abs_le q r W u i hq hn hu))
      have h := ih (q + f) (r + (p : ℕ) + Nat.clog 2 (W + 1))
        (fun i => max 0 (A.integerEval q u i)) hqr ht hnext
      change |tail.integerEval f (q + f) (fun i => max 0 (A.integerEval q u i))| ≤ _
      convert h using 1
      congr 1
      simp only [depth]
      ring

end Layers

namespace Network

/-- The grid numerator obeys the magnitude bound with exponent `B - 2`. -/
theorem gridNumerator_abs_le (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) :
    |Φ.gridNumerator m j| ≤ (2 : ℤ) ^ (Φ.B m - 2) := by
  have hu : ∀ _i : Fin 1, |(j.val : ℤ)| ≤ (2 : ℤ) ^ m := by
    intro _i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast j.isLt.le
  have h := Φ.layers.integerEval_abs_le Φ.f.val m m Φ.maxWidth
    (fun _ => (j.val : ℤ)) (Nat.le_of_lt_succ Φ.f.isLt) le_rfl le_rfl hu
  have he : Φ.B m - 2 = m + Φ.depth * ((Φ.p : ℕ) + Nat.clog 2 (Φ.maxWidth + 1)) := by
    unfold B
    omega
  rw [he]
  exact h

/-- The exact numerator lies in the usual `B`-bit signed integer interval. -/
theorem gridNumerator_signed_bounds (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) :
    -(2 : ℤ) ^ (Φ.B m - 1) ≤ Φ.gridNumerator m j ∧
      Φ.gridNumerator m j < (2 : ℤ) ^ (Φ.B m - 1) := by
  have h := abs_le.mp (Φ.gridNumerator_abs_le m j)
  have hp : (0 : ℤ) < 2 ^ (Φ.B m - 2) := by positivity
  have he : Φ.B m - 1 = (Φ.B m - 2) + 1 := by unfold B; omega
  rw [he, pow_succ]
  omega

end Network
end Autoformalization.ReLUQuadrature
