module

public import Autoformalization.ReLUQuadrature.PiecewiseAffine

import Mathlib.Algebra.BigOperators.Fin
import Init.Omega

/-! Concatenation and finite cellwise refinement of literal affine partitions. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.AffinePartition

variable {ι : Type*} {F : ℝ → ι → ℝ} {a b c : ℝ}

/-- Concatenated endpoint sequence, retaining the common endpoint only once. -/
def appendPoint (P : AffinePartition F a b) (Q : AffinePartition F b c)
    (i : Fin (P.numPieces + Q.numPieces + 1)) : ℝ :=
  if hi : i.val ≤ P.numPieces then P.point ⟨i.val, by omega⟩
  else Q.point ⟨i.val - P.numPieces, by have := i.isLt; omega⟩

theorem appendPoint_eq_left (P : AffinePartition F a b) (Q : AffinePartition F b c)
    (i : Fin (P.numPieces + Q.numPieces + 1)) (hi : i.val ≤ P.numPieces) :
    appendPoint P Q i = P.point ⟨i.val, by omega⟩ := by
  simp only [appendPoint, dite_eq_left hi]

theorem appendPoint_eq_right (P : AffinePartition F a b) (Q : AffinePartition F b c)
    (i : Fin (P.numPieces + Q.numPieces + 1)) (hi : P.numPieces ≤ i.val) :
    appendPoint P Q i = Q.point ⟨i.val - P.numPieces, by have := i.isLt; omega⟩ := by
  by_cases hieq : i.val = P.numPieces
  · rw [appendPoint_eq_left P Q i (by omega)]
    have hleft : (⟨i.val, by omega⟩ : Fin (P.numPieces + 1)) = Fin.last P.numPieces :=
      Fin.ext hieq
    have hright : (⟨i.val - P.numPieces, by have := i.isLt; omega⟩ :
        Fin (Q.numPieces + 1)) = 0 := Fin.ext (by dsimp; omega)
    rw [hleft, hright, P.last_point, Q.first_point]
  · simp only [appendPoint, dite_eq_right (show ¬i.val ≤ P.numPieces by omega)]

/-- Join two affine partitions at their shared endpoint. The cell counts add exactly. -/
def append (P : AffinePartition F a b) (Q : AffinePartition F b c) :
    AffinePartition F a c where
  numPieces := P.numPieces + Q.numPieces
  numPieces_pos := by have := P.numPieces_pos; omega
  point := appendPoint P Q
  monotone_point := by
    intro i j hij
    have hijv : i.val ≤ j.val := hij
    by_cases hj : j.val ≤ P.numPieces
    · rw [appendPoint_eq_left P Q i (by omega), appendPoint_eq_left P Q j hj]
      exact P.monotone_point hijv
    by_cases hi : P.numPieces ≤ i.val
    · rw [appendPoint_eq_right P Q i hi, appendPoint_eq_right P Q j (by omega)]
      exact Q.monotone_point (Nat.sub_le_sub_right hijv P.numPieces)
    rw [appendPoint_eq_left P Q i (by omega), appendPoint_eq_right P Q j (by omega)]
    have hP : P.point ⟨i.val, by omega⟩ ≤ b := by
      calc
        _ ≤ P.point (Fin.last P.numPieces) := P.monotone_point (Fin.le_last _)
        _ = b := P.last_point
    have hQ : b ≤ Q.point ⟨j.val - P.numPieces, by have := j.isLt; omega⟩ := by
      calc
        b = Q.point 0 := Q.first_point.symm
        _ ≤ _ := Q.monotone_point (Fin.zero_le _)
    exact hP.trans hQ
  first_point := by
    rw [appendPoint_eq_left P Q 0 (by simp only [Fin.val_zero]; omega)]
    exact P.first_point
  last_point := by
    rw [appendPoint_eq_right P Q (Fin.last _) (by simp only [Fin.val_last]; omega)]
    convert Q.last_point using 1
    apply congrArg Q.point
    apply Fin.ext
    simp only [Fin.val_last, Nat.add_sub_cancel_left]
  affine_cell := by
    intro i j
    by_cases hi : i.val < P.numPieces
    · rw [appendPoint_eq_left P Q i.castSucc (by simp only [Fin.val_castSucc]; omega),
        appendPoint_eq_left P Q i.succ (by simp only [Fin.val_succ]; omega)]
      exact P.affine_cell ⟨i.val, hi⟩ j
    · have hi' : P.numPieces ≤ i.val := Nat.le_of_not_gt hi
      rw [appendPoint_eq_right P Q i.castSucc (by simpa only [Fin.val_castSucc] using hi'),
        appendPoint_eq_right P Q i.succ (by simp only [Fin.val_succ]; omega)]
      have hq : i.val - P.numPieces < Q.numPieces := by have := i.isLt; omega
      convert Q.affine_cell ⟨i.val - P.numPieces, hq⟩ j using 1
      · rfl
      · apply congrArg Q.point
        apply Fin.ext
        change i.val + 1 - P.numPieces = i.val - P.numPieces + 1
        omega

@[simp] theorem append_numPieces (P : AffinePartition F a b) (Q : AffinePartition F b c) :
    (P.append Q).numPieces = P.numPieces + Q.numPieces := rfl

/-- Gluing a positive finite sequence of cell partitions adds their cell counts. -/
theorem exists_of_cells {n : ℕ} (hn : 0 < n) (q : Fin (n + 1) → ℝ)
    (Q : ∀ i : Fin n, AffinePartition F (q i.castSucc) (q i.succ)) :
    ∃ P : AffinePartition F (q 0) (q (Fin.last n)),
      P.numPieces = ∑ i, (Q i).numPieces := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hnzero : n = 0
    · subst n
      exact ⟨Q 0, (Fin.sum_univ_one (fun i => (Q i).numPieces)).symm⟩
    have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
    let qt : Fin (n + 1) → ℝ := fun i => q i.succ
    let Qt : ∀ i : Fin n, AffinePartition F (qt i.castSucc) (qt i.succ) :=
      fun i => Q i.succ
    obtain ⟨P, hP⟩ := ih hnpos qt Qt
    refine ⟨(Q 0).append P, ?_⟩
    rw [append_numPieces, hP, Fin.sum_univ_succ]

/-- Uniform per-cell refinement multiplies the outer number of cells by the cap. -/
theorem exists_refinement {κ : Type*} {G : ℝ → κ → ℝ} (P : AffinePartition G a b) (cap : ℕ)
    (h : ∀ i : Fin P.numPieces,
      ∃ Q : AffinePartition F (P.point i.castSucc) (P.point i.succ),
        Q.numPieces ≤ cap) :
    ∃ Q : AffinePartition F a b, Q.numPieces ≤ P.numPieces * cap := by
  classical
  choose Q hQ using h
  obtain ⟨R, hR⟩ := exists_of_cells P.numPieces_pos P.point Q
  have hsum : ∑ i, (Q i).numPieces ≤ ∑ _i : Fin P.numPieces, cap :=
    Finset.sum_le_sum (fun i _ => hQ i)
  have hbound : R.numPieces ≤ P.numPieces * cap := by
    rw [hR]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum
  exact ⟨{
    numPieces := R.numPieces
    numPieces_pos := R.numPieces_pos
    point := R.point
    monotone_point := R.monotone_point
    first_point := R.first_point.trans P.first_point
    last_point := R.last_point.trans P.last_point
    affine_cell := R.affine_cell
  }, hbound⟩

end Autoformalization.ReLUQuadrature.AffinePartition
