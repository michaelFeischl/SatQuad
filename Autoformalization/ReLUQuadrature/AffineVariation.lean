module

public import Autoformalization.ReLUQuadrature.PiecewiseAffine
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Variation of scalar affine pieces and finite ordered affine partitions. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem eVariationOn_neg (F : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -F x) s = eVariationOn F s := by
  unfold eVariationOn
  simp only [edist_dist, Real.dist_eq, neg_sub_neg, abs_sub_comm]

theorem AffineOnInterval.eVariationOn_eq {F : ℝ → ℝ} {a b : ℝ}
    (h : AffineOnInterval F a b) (hab : a ≤ b) :
    eVariationOn F (Set.Icc a b) = ENNReal.ofReal |F b - F a| := by
  obtain ⟨s, t, hF⟩ := h
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  rcases le_total 0 s with hs | hs
  · have hm : MonotoneOn F (Set.Icc a b) := by
      intro x hx y hy hxy
      rw [hF x hx.1 hx.2, hF y hy.1 hy.2]
      exact add_le_add (mul_le_mul_of_nonneg_left hxy hs) le_rfl
    have hv := hm.eVariationOn_eq ha hb
    rw [Set.inter_self] at hv
    rw [hv, abs_of_nonneg (sub_nonneg.mpr (hm ha hb hab))]
  · have hm : MonotoneOn (fun x => -F x) (Set.Icc a b) := by
      intro x hx y hy hxy
      rw [neg_le_neg_iff, hF x hx.1 hx.2, hF y hy.1 hy.2]
      exact add_le_add (mul_le_mul_of_nonpos_left hxy hs) le_rfl
    have hv := hm.eVariationOn_eq ha hb
    rw [Set.inter_self, eVariationOn_neg] at hv
    have hba : F b ≤ F a := neg_le_neg_iff.mp (hm ha hb hab)
    rw [hv, abs_of_nonpos (sub_nonpos.mpr hba)]
    congr 1
    ring

theorem AffineOnInterval.eVariationOn_le_one {F : ℝ → ℝ} {a b : ℝ}
    (h : AffineOnInterval F a b) (hab : a ≤ b)
    (ha : F a ∈ Set.Icc (0 : ℝ) 1) (hb : F b ∈ Set.Icc (0 : ℝ) 1) :
    eVariationOn F (Set.Icc a b) ≤ 1 := by
  rw [h.eVariationOn_eq hab]
  have hh : |F b - F a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  exact (ENNReal.ofReal_le_ofReal hh).trans_eq ENNReal.ofReal_one

namespace AffinePartition

/-- Extend the ordered partition constantly after its last point. -/
@[expose] def extendedPoint {ι : Type*} {F : ℝ → ι → ℝ} {a b : ℝ}
    (P : AffinePartition F a b) (i : ℕ) : ℝ :=
  P.point ⟨min i P.numPieces, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem extendedPoint_monotone {ι : Type*} {F : ℝ → ι → ℝ} {a b : ℝ}
    (P : AffinePartition F a b) : Monotone P.extendedPoint := by
  intro i j hij
  apply P.monotone_point
  exact min_le_min_right _ hij

theorem extendedPoint_fin {ι : Type*} {F : ℝ → ι → ℝ} {a b : ℝ}
    (P : AffinePartition F a b) (i : Fin (P.numPieces + 1)) :
    P.extendedPoint i.val = P.point i := by
  unfold extendedPoint
  congr 1
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

/-- The total variation of a range-bounded scalar affine partition is at most its size. -/
theorem eVariationOn_le_numPieces {F : ℝ → ℝ} {a b : ℝ}
    (P : AffinePartition (fun x (_ : Fin 1) => F x) a b)
    (hF : ∀ x ∈ Set.Icc a b, F x ∈ Set.Icc (0 : ℝ) 1) :
    eVariationOn F (Set.Icc a b) ≤ (P.numPieces : ENNReal) := by
  have hpoint (i : Fin (P.numPieces + 1)) : P.point i ∈ Set.Icc a b := by
    constructor
    · simpa only [P.first_point] using P.monotone_point (Fin.zero_le i)
    · simpa only [P.last_point] using P.monotone_point (Fin.le_last i)
  have hsum := eVariationOn.sum' F P.extendedPoint_monotone (n := P.numPieces)
  have hzero : P.extendedPoint 0 = a :=
    (P.extendedPoint_fin 0).trans P.first_point
  have hlast : P.extendedPoint P.numPieces = b :=
    (P.extendedPoint_fin (Fin.last P.numPieces)).trans P.last_point
  rw [hzero, hlast, ← Fin.sum_univ_eq_sum_range] at hsum
  rw [← hsum]
  calc
    _ ≤ ∑ _i : Fin P.numPieces, (1 : ENNReal) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : P.extendedPoint i.val = P.point i.castSucc := P.extendedPoint_fin i.castSucc
      have hj : P.extendedPoint (i.val + 1) = P.point i.succ := P.extendedPoint_fin i.succ
      rw [hi, hj]
      exact (P.affine_cell i 0).eVariationOn_le_one
        (P.monotone_point (by exact_mod_cast Nat.le_succ i.val))
        (hF _ (hpoint _)) (hF _ (hpoint _))
    _ = _ := by simp

end AffinePartition

end Autoformalization.ReLUQuadrature
