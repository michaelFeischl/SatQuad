module

public import Autoformalization.ReLUQuadrature.Counting
public import Autoformalization.ReLUQuadrature.BitVectors

import Mathlib.Logic.Equiv.Prod

/-! Exact fiber counting for a Boolean circuit that compares a threshold word. -/

public section

namespace Autoformalization.ReLUQuadrature

/-- Separate primary grid bits from appended threshold bits, preserving each block order. -/
@[expose] def splitBitsEquiv (m k : ℕ) :
    (Fin (m + k) → Bool) ≃ (Fin m → Bool) × (Fin k → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin k) Bool)

theorem splitBitsEquiv_left (m k : ℕ) (input : Fin (m + k) → Bool) (j : Fin m) :
    (splitBitsEquiv m k input).1 j = input (j.castAdd k) := rfl

theorem splitBitsEquiv_right (m k : ℕ) (input : Fin (m + k) → Bool) (j : Fin k) :
    (splitBitsEquiv m k input).2 j = input (j.natAdd m) := rfl

theorem card_threshold_inputs (m k : ℕ) (Y : Fin (2 ^ m) → ℕ)
    (hY : ∀ j, Y j ≤ 2 ^ k) :
    (Finset.univ.filter fun input : Fin (m + k) → Bool =>
      bitsValue (splitBitsEquiv m k input).2 <
        Y (bitsEquivFin m (splitBitsEquiv m k input).1)).card = ∑ j, Y j := by
  rw [← Fintype.card_subtype]
  let predicate := fun (p : (Fin m → Bool) × (Fin k → Bool)) =>
    bitsValue p.2 < Y (bitsEquivFin m p.1)
  calc
    _ = Fintype.card {p // predicate p} :=
      Fintype.card_congr ((splitBitsEquiv m k).subtypeEquiv (fun _ => Iff.rfl))
    _ = Fintype.card (Σ a : Fin m → Bool, {b : Fin k → Bool // bitsValue b < Y (bitsEquivFin m a)}) :=
      Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
        (fun a : Fin m → Bool => fun b : Fin k → Bool => bitsValue b < Y (bitsEquivFin m a)))
    _ = ∑ a : Fin m → Bool,
        Fintype.card {b : Fin k → Bool // bitsValue b < Y (bitsEquivFin m a)} := Fintype.card_sigma
    _ = ∑ a : Fin m → Bool, Y (bitsEquivFin m a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Fintype.card_congr (bitsBelowEquivFin k _ (hY _))).trans (Fintype.card_fin _)
    _ = _ := Equiv.sum_comp (bitsEquivFin m) Y

/-- A semantic comparison certificate discharges the finite counting part of the CNF construction.
The actual comparison circuit is built separately; this helper does not postulate a compiler. -/
theorem BooleanCircuit.modelCount_eq_sum_of_threshold {m k : ℕ}
    (c : BooleanCircuit (m + k) 1) (Y : Fin (2 ^ m) → ℕ) (hY : ∀ j, Y j ≤ 2 ^ k)
    (hcorrect : ∀ input, c.eval input 0 = true ↔
      bitsValue (splitBitsEquiv m k input).2 <
        Y (bitsEquivFin m (splitBitsEquiv m k input).1)) :
    c.acceptingCNF.modelCount = ∑ j, Y j := by
  rw [c.acceptingCNF_modelCount]
  have hfilter := Finset.filter_congr (s := Finset.univ) (fun input _ => hcorrect input)
  rw [hfilter]
  exact card_threshold_inputs m k Y hY

end Autoformalization.ReLUQuadrature
