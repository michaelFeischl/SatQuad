module

public import Autoformalization.ReLUQuadrature.BasicBounds
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact maximum-norm Lipschitz bounds and continuity of finite ReLU networks. -/

public section

namespace Autoformalization.ReLUQuadrature

namespace Layer

/-- Every absolute row sum is bounded by the frozen maximum row sum. -/
theorem rowSum_le_normInf {p n m : ℕ+} (A : Layer p n m) (f : ℕ)
    (i : Fin (m : ℕ)) :
    ∑ j : Fin (n : ℕ), |(A.weight i j).val / (2 : ℝ) ^ f| ≤ A.normInf f := by
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun i : Fin (m : ℕ) => ∑ j : Fin (n : ℕ),
      (⟨|(A.weight i j).val / (2 : ℝ) ^ f|, abs_nonneg _⟩ : NNReal))
    (Finset.mem_univ i)
  have hs := NNReal.coe_sum Finset.univ (fun j : Fin (n : ℕ) =>
    (⟨|(A.weight i j).val / (2 : ℝ) ^ f|, abs_nonneg _⟩ : NNReal))
  exact hs ▸ NNReal.coe_mono h

/-- The exact affine map has Lipschitz constant equal to its maximum absolute row sum. -/
theorem lipschitz_realize {p n m : ℕ+} (A : Layer p n m) (f : ℕ) :
    LipschitzWith ⟨A.normInf f, A.normInf_nonneg f⟩ (A.realize f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (A.normInf_nonneg f) dist_nonneg)).2
  intro i
  rw [Real.dist_eq, realize, realize, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin (n : ℕ),
        ((A.weight i j).val / (2 : ℝ) ^ f * x j -
         (A.weight i j).val / (2 : ℝ) ^ f * y j)|
      ≤ ∑ j : Fin (n : ℕ),
        |(A.weight i j).val / (2 : ℝ) ^ f * x j -
         (A.weight i j).val / (2 : ℝ) ^ f * y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (n : ℕ),
        |(A.weight i j).val / (2 : ℝ) ^ f| * |x j - y j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_sub, abs_mul]
    _ ≤ ∑ j : Fin (n : ℕ), |(A.weight i j).val / (2 : ℝ) ^ f| * dist x y := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.dist_eq] using dist_le_pi_dist x y j) (abs_nonneg _)
    _ = (∑ j : Fin (n : ℕ), |(A.weight i j).val / (2 : ℝ) ^ f|) * dist x y :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ A.normInf f * dist x y :=
      mul_le_mul_of_nonneg_right (A.rowSum_le_normInf f i) dist_nonneg

theorem continuous_realize {p n m : ℕ+} (A : Layer p n m) (f : ℕ) :
    Continuous (A.realize f) := (A.lipschitz_realize f).continuous

end Layer

/-- Coordinatewise ReLU is nonexpansive for the finite maximum metric. -/
theorem relu_lipschitz (ι : Type*) [Fintype ι] :
    LipschitzWith 1 (fun x : ι → ℝ => fun i => max 0 (x i)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  have h := ((LipschitzWith.id (α := ℝ)).const_max 0).dist_le_mul (x i) (y i)
  have hi : dist (max 0 (x i)) (max 0 (y i)) ≤ dist (x i) (y i) := by
    simpa only [NNReal.coe_one, one_mul, id_eq] using h
  exact hi.trans (dist_le_pi_dist x y i)

namespace Layers

/-- The recursive realization preserves the product of the exact layer constants. -/
theorem dist_realize_le {p n : ℕ+} (N : Layers p n) (f : ℕ)
    (x y : Fin (n : ℕ) → ℝ) :
    dist (N.realize f x) (N.realize f y) ≤ N.K f * dist x y := by
  induction N with
  | output A =>
    exact (dist_le_pi_dist (A.realize f x) (A.realize f y) 0).trans
      ((A.lipschitz_realize f).dist_le_mul x y)
  | hidden width A tail ih =>
    have hr : dist (fun i => max 0 (A.realize f x i))
        (fun i => max 0 (A.realize f y i)) ≤ dist (A.realize f x) (A.realize f y) := by
      simpa only [NNReal.coe_one, one_mul] using
        (relu_lipschitz (Fin (width : ℕ))).dist_le_mul (A.realize f x) (A.realize f y)
    have ha := hr.trans ((A.lipschitz_realize f).dist_le_mul x y)
    calc
      dist ((Layers.hidden width A tail).realize f x)
          ((Layers.hidden width A tail).realize f y)
        ≤ tail.K f * dist (fun i => max 0 (A.realize f x i))
            (fun i => max 0 (A.realize f y i)) := ih _ _
      _ ≤ tail.K f * (A.normInf f * dist x y) :=
        mul_le_mul_of_nonneg_left ha (tail.K_nonneg f)
      _ = (Layers.hidden width A tail).K f * dist x y := by
        rw [K, ← mul_assoc, mul_comm (tail.K f)]

theorem lipschitz_realize {p n : ℕ+} (N : Layers p n) (f : ℕ) :
    LipschitzWith ⟨N.K f, N.K_nonneg f⟩ (N.realize f) :=
  LipschitzWith.of_dist_le_mul (N.dist_realize_le f)

theorem continuous_realize {p n : ℕ+} (N : Layers p n) (f : ℕ) :
    Continuous (N.realize f) := (N.lipschitz_realize f).continuous

end Layers

namespace Network

/-- Global regularity follows from network data; no regularity premise is needed. -/
theorem lipschitz_realize (Φ : Network) :
    LipschitzWith ⟨Φ.K, Φ.K_nonneg⟩ Φ.realize := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (Φ.realize x) (Φ.realize y) ≤ Φ.K * dist x y
  simpa only [realize, K, dist_pi_const] using
    Φ.layers.dist_realize_le Φ.f.val (fun _ => x) (fun _ => y)

theorem dist_realize_le (Φ : Network) (x y : ℝ) :
    dist (Φ.realize x) (Φ.realize y) ≤ Φ.K * dist x y :=
  Φ.lipschitz_realize.dist_le_mul x y

theorem continuous_realize (Φ : Network) : Continuous Φ.realize :=
  Φ.lipschitz_realize.continuous

end Network
end Autoformalization.ReLUQuadrature
