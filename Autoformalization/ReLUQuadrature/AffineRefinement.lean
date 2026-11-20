module

public import Autoformalization.ReLUQuadrature.PiecewiseAffine
public import Autoformalization.ReLUQuadrature.Semantics.LayerRealize

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Init.Omega

/-! A shared ordered refinement for finitely many scalar ReLU preactivations. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Any scalar function is affine on a degenerate closed interval. -/
theorem AffineOnInterval.singleton (F : ℝ → ℝ) (a : ℝ) :
    AffineOnInterval F a a := by
  refine ⟨0, F a, ?_⟩
  intro x hax hxa
  have hx : x = a := le_antisymm hxa hax
  simp only [hx, zero_mul, zero_add]

/-- Sorting one cut per coordinate gives at most width+1 common affine cells.
This is a general partition construction; the ReLU cuts are supplied below. -/
theorem AffinePartition.exists_of_coordinate_splits {w : ℕ} (F : ℝ → Fin w → ℝ)
    (a b : ℝ) (hab : a ≤ b) (c : Fin w → ℝ)
    (hc : ∀ j, a ≤ c j ∧ c j ≤ b)
    (hl : ∀ j, AffineOnInterval (fun x => F x j) a (c j))
    (hr : ∀ j, AffineOnInterval (fun x => F x j) (c j) b) :
    ∃ P : AffinePartition F a b, P.numPieces ≤ w + 1 := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact ⟨AffinePartition.oneCell F a a le_rfl
      (fun j => AffineOnInterval.singleton (fun x => F x j) a), Nat.le_add_left 1 w⟩
  let s : Finset ℝ := insert a (insert b (Finset.univ.image c))
  have ha : a ∈ s := Finset.mem_insert_self _ _
  have hb : b ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc_mem (j : Fin w) : c j ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ j)))
  have hs_bounds (x : ℝ) (hx : x ∈ s) : a ≤ x ∧ x ≤ b := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hab⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hab, le_rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hc j
  have hs_two : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, ne_of_lt hab'⟩
  have hs_size : s.card ≤ w + 2 := by
    have h₁ := Finset.card_insert_le a (insert b (Finset.univ.image c))
    have h₂ := Finset.card_insert_le b (Finset.univ.image c)
    have h₃ : (Finset.univ.image c).card ≤ w := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (s := Finset.univ) (f := c))
    dsimp only [s]
    omega
  let n := s.card - 1
  have hn : 0 < n := by dsimp only [n]; omega
  have hs_card : s.card = n + 1 := by dsimp only [n]; omega
  let e : Fin (n + 1) ↪o ℝ := s.orderEmbOfFin hs_card
  have he_mem (i : Fin (n + 1)) : e i ∈ s := s.orderEmbOfFin_mem hs_card i
  have he_surj (x : ℝ) (hx : x ∈ s) : ∃ i : Fin (n + 1), e i = x := by
    have h_range : Set.range e = s := Finset.range_orderEmbOfFin s hs_card
    rw [← Finset.mem_coe, ← h_range] at hx
    exact hx
  have he_first : e 0 = a := by
    obtain ⟨i, hi⟩ := he_surj a ha
    exact le_antisymm (hi ▸ e.monotone (Fin.zero_le i)) (hs_bounds _ (he_mem 0)).1
  have he_last : e (Fin.last n) = b := by
    obtain ⟨i, hi⟩ := he_surj b hb
    exact le_antisymm (hs_bounds _ (he_mem _)).2 (hi ▸ e.monotone (Fin.le_last i))
  refine ⟨{
    numPieces := n
    numPieces_pos := hn
    point := e
    monotone_point := e.monotone
    first_point := he_first
    last_point := he_last
    affine_cell := ?_
  }, ?_⟩
  · intro i j
    obtain ⟨q, hq⟩ := he_surj (c j) (hc_mem j)
    by_cases hqi : q ≤ i.castSucc
    · have hleft : c j ≤ e i.castSucc := hq ▸ e.monotone hqi
      exact (hr j).mono hleft (hs_bounds _ (he_mem i.succ)).2
    · have hiq : i.succ ≤ q := by
        change i.val + 1 ≤ q.val
        change ¬q.val ≤ i.val at hqi
        omega
      have hright : e i.succ ≤ c j := hq ▸ e.monotone hiq
      exact (hl j).mono (hs_bounds _ (he_mem i.castSucc)).1 hright
  · dsimp only [n]
    omega

/-- ReLU applied to w scalar affine functions has at most w+1 common affine pieces. -/
theorem exists_relu_affine_partition {w : ℕ} (F : ℝ → Fin w → ℝ)
    (a b : ℝ) (hab : a ≤ b)
    (hF : ∀ j, AffineOnInterval (fun x => F x j) a b) :
    ∃ P : AffinePartition (fun x j => max 0 (F x j)) a b,
      P.numPieces ≤ w + 1 := by
  classical
  have hsplit := fun j => (hF j).relu_split hab
  choose c hac hcb hl hr using hsplit
  exact AffinePartition.exists_of_coordinate_splits _ a b hab c
    (fun j => ⟨hac j, hcb j⟩) hl hr

/-- Finite affine combinations preserve affine agreement on the current cell. -/
theorem AffineOnInterval.linearCombination {ι : Type*} [Fintype ι]
    (F : ℝ → ι → ℝ) (a b d : ℝ) (v : ι → ℝ)
    (hF : ∀ j, AffineOnInterval (fun x => F x j) a b) :
    AffineOnInterval (fun x => d + ∑ j, v j * F x j) a b := by
  classical
  choose s t hst using hF
  refine ⟨∑ j, v j * s j, d + ∑ j, v j * t j, ?_⟩
  intro x hax hxb
  change d + ∑ j, v j * F x j = _
  simp_rw [hst _ x hax hxb]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- The actual fixed-point affine layer preserves affine coordinates on each cell. -/
theorem Layer.affineOnInterval_realize {p n m : ℕ+} (A : Layer p n m) (f : ℕ)
    (F : ℝ → Fin (n : ℕ) → ℝ) (a b : ℝ)
    (hF : ∀ j, AffineOnInterval (fun x => F x j) a b) (i : Fin (m : ℕ)) :
    AffineOnInterval (fun x => A.realize f (F x) i) a b :=
  AffineOnInterval.linearCombination F a b ((A.bias i).val / (2 : ℝ) ^ f)
    (fun j => (A.weight i j).val / (2 : ℝ) ^ f) hF

/-- The actual hidden-layer operation admits at most output-width+1 affine cells. -/
theorem Layer.exists_relu_affine_partition {p n m : ℕ+} (A : Layer p n m) (f : ℕ)
    (F : ℝ → Fin (n : ℕ) → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hF : ∀ j, AffineOnInterval (fun x => F x j) a b) :
    ∃ P : AffinePartition (fun x i => max 0 (A.realize f (F x) i)) a b,
      P.numPieces ≤ (m : ℕ) + 1 :=
  Autoformalization.ReLUQuadrature.exists_relu_affine_partition _ a b hab
    (A.affineOnInterval_realize f F a b hF)

end Autoformalization.ReLUQuadrature
