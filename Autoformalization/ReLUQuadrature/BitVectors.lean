module

public import Autoformalization.ReLUQuadrature.Semantics.BitsValue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev

/-! Fixed-width, most-significant-first bit words and exact threshold cardinalities. -/

public section

namespace Autoformalization.ReLUQuadrature

/-- Reverse the digit order of Mathlib's little-endian radix equivalence. -/
@[expose] def bitsEquivFin (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Fin.revPerm : Equiv.Perm (Fin m)) finTwoEquiv.symm).trans
    finFunctionFinEquiv

/-- The equivalence's numeric value is exactly the frozen source bit sum. -/
@[simp] theorem bitsEquivFin_val {m : ℕ} (b : Fin m → Bool) :
    (bitsEquivFin m b).val = bitsValue b := by
  change (finFunctionFinEquiv (fun i : Fin m => finTwoEquiv.symm (b i.rev))).val = _
  rw [finFunctionFinEquiv_apply]
  calc
    ∑ i : Fin m, (finTwoEquiv.symm (b i.rev)).val * 2 ^ i.val =
        ∑ i : Fin m, (finTwoEquiv.symm (b i.rev.rev)).val * 2 ^ i.rev.val :=
      (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m)) (fun i : Fin m =>
        (finTwoEquiv.symm (b i.rev)).val * 2 ^ i.val)).symm
    _ = bitsValue b := by
      unfold bitsValue
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.rev_rev]
      have hrev : i.rev.val = m - 1 - i.val := by
        rw [Fin.val_rev]
        omega
      rw [hrev]
      cases b i <;> simp [finTwoEquiv]

/-- Every m-bit word encodes a natural strictly below 2^m, also for m=0. -/
theorem bitsValue_lt_two_pow {m : ℕ} (b : Fin m → Bool) : bitsValue b < 2 ^ m := by
  rw [← bitsEquivFin_val]
  exact (bitsEquivFin m b).isLt

/-- The inverse is the explicit quotient-and-remainder binary digit formula. -/
theorem bitsEquivFin_symm_apply {m : ℕ} (j : Fin (2 ^ m)) (i : Fin m) :
    (bitsEquivFin m).symm j i = (j.val / 2 ^ (m - 1 - i.val) % 2 == 1) := by
  change (j.val / 2 ^ i.rev.val % 2 == 1) = _
  have hrev : i.rev.val = m - 1 - i.val := by
    rw [Fin.val_rev]
    omega
  rw [hrev]

/-- Decoding the inverse word recovers the bounded integer. -/
@[simp] theorem bitsValue_bitsEquivFin_symm {m : ℕ} (j : Fin (2 ^ m)) :
    bitsValue ((bitsEquivFin m).symm j) = j.val := by
  rw [← bitsEquivFin_val, Equiv.apply_symm_apply]

/-- Extracting a bit from the frozen weighted sum recovers that original bit. -/
theorem bitsValue_digit {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    (bitsValue b / 2 ^ (m - 1 - i.val) % 2 == 1) = b i := by
  have h := congrFun ((bitsEquivFin m).symm_apply_apply b) i
  simpa only [bitsEquivFin_symm_apply, bitsEquivFin_val] using h

/-- The frozen numeric interpretation is injective on fixed-width words. -/
theorem bitsValue_injective {m : ℕ} : Function.Injective (@bitsValue m) := by
  intro a b h
  apply (bitsEquivFin m).injective
  apply Fin.ext
  simpa only [bitsEquivFin_val] using h

/-- Words below a threshold correspond exactly to the initial segment of that size. -/
@[expose] def bitsBelowEquivFin (m z : ℕ) (hz : z ≤ 2 ^ m) :
    {b : Fin m → Bool // bitsValue b < z} ≃ Fin z where
  toFun b := ⟨bitsValue b.val, b.property⟩
  invFun j := ⟨(bitsEquivFin m).symm ⟨j.val, lt_of_lt_of_le j.isLt hz⟩, by
    simpa only [bitsValue_bitsEquivFin_symm] using j.isLt⟩
  left_inv b := by
    apply Subtype.ext
    apply (bitsEquivFin m).injective
    simp only [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [bitsEquivFin_val]
  right_inv j := by
    apply Fin.ext
    exact bitsValue_bitsEquivFin_symm ⟨j.val, lt_of_lt_of_le j.isLt hz⟩

/-- Exact threshold count, including zero and the full range endpoint. -/
theorem card_bitsValue_lt (m z : ℕ) (hz : z ≤ 2 ^ m) :
    (Finset.univ.filter fun b : Fin m → Bool => bitsValue b < z).card = z := by
  rw [← Fintype.card_subtype (fun b : Fin m → Bool => bitsValue b < z)]
  exact (Fintype.card_congr (bitsBelowEquivFin m z hz)).trans (Fintype.card_fin z)

end Autoformalization.ReLUQuadrature
