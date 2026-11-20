module

public import Autoformalization.ReLUQuadrature.ResourceBounds
public import Autoformalization.ReLUQuadrature.Semantics.LayerEncode

import Mathlib.Tactic.Ring

/-! Explicit row-major sign/magnitude RAM records and their source architecture bounds. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Two natural memory cells, retaining the source sign and exact unsigned magnitude. -/
def signedParameterWords (z : ℤ) : List ℕ := [(decide (z < 0)).toNat, z.natAbs]

theorem flatMap_length_eq_of_const {α β : Type} (xs : List α) (f : α → List β) (n : ℕ)
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy)), List.length_cons]
    ring

theorem signedParameterWords_list_length (xs : List ℤ) :
    (xs.flatMap signedParameterWords).length = 2*xs.length := by
  rw [flatMap_length_eq_of_const xs signedParameterWords 2 (by intro z _; rfl), Nat.mul_comm]

namespace Layer

/-- Input/output widths followed by row-major signed weight pairs and signed bias pairs. -/
def parameterWords {p n m : ℕ+} (A : Layer p n m) : List ℕ :=
  [(n : ℕ), (m : ℕ)] ++
    ((List.ofFn fun i : Fin (m : ℕ) =>
      List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val).flatMap
        (fun row => row.flatMap signedParameterWords)) ++
    (List.ofFn fun i : Fin (m : ℕ) => (A.bias i).val).flatMap signedParameterWords

theorem parameterWords_length {p n m : ℕ+} (A : Layer p n m) :
    A.parameterWords.length = 2+2*(m : ℕ)*(n : ℕ)+2*(m : ℕ) := by
  have hr (row : List ℤ)
      (h : row ∈ List.ofFn fun i : Fin (m : ℕ) =>
        List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val) :
      (row.flatMap signedParameterWords).length = 2*(n : ℕ) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    rw [signedParameterWords_list_length, List.length_ofFn]
  simp only [parameterWords, List.length_append, List.length_cons, List.length_nil,
    flatMap_length_eq_of_const _ _ _ hr, signedParameterWords_list_length, List.length_ofFn]
  ring

theorem parameterWords_length_le {p n m : ℕ+} (A : Layer p n m) (W : ℕ)
    (hn : (n : ℕ) ≤ W) (hm : (m : ℕ) ≤ W) : A.parameterWords.length ≤ 6*W^2 := by
  have hp : 0 < W := n.pos.trans_le hn
  have hWW : W ≤ W^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right W hp
  have hmn : (m : ℕ)*(n : ℕ) ≤ W^2 := by simpa only [pow_two] using Nat.mul_le_mul hm hn
  rw [parameterWords_length]
  nlinarith

end Layer

namespace Layers

/-- One layer-kind cell precedes each literal affine record; the final tag is zero. -/
def parameterWords {p n : ℕ+} : Layers p n → List ℕ
  | .output A => 0 :: A.parameterWords
  | .hidden _ A tail => 1 :: (A.parameterWords ++ tail.parameterWords)

theorem parameterWords_length_le {p n : ℕ+} (N : Layers p n) (W : ℕ)
    (hW : N.maxWidth ≤ W) : N.parameterWords.length ≤ 7*N.depth*W^2 := by
  induction N with
  | output A =>
    have hn := (Layers.output A).inputWidth_le_maxWidth.trans hW
    have hpos := (Layers.output A).one_le_maxWidth.trans hW
    have ha := A.parameterWords_length_le W hn hpos
    simp only [parameterWords, List.length_cons, depth, Nat.mul_one]
    nlinarith
  | @hidden n width A tail ih =>
    have hn := (Layers.hidden width A tail).inputWidth_le_maxWidth.trans hW
    have hw := (hiddenWidth_le_maxWidth width A tail).trans hW
    have ht := (tail_maxWidth_le width A tail).trans hW
    have hpos := (Layers.hidden width A tail).one_le_maxWidth.trans hW
    have ha := A.parameterWords_length_le W hn hw
    have hh := ih ht
    simp only [parameterWords, List.length_cons, List.length_append, depth]
    nlinarith

end Layers

theorem Network.parameterWords_length_le_S (Φ : Network) (m : ℕ) :
    Φ.layers.parameterWords.length ≤ 7*Φ.S m := by
  have h := Φ.layers.parameterWords_length_le Φ.maxWidth le_rfl
  change Φ.layers.parameterWords.length ≤ 7*Φ.depth*Φ.maxWidth^2 at h
  have hp : Φ.depth*Φ.maxWidth^2 ≤ Φ.depth*Φ.maxWidth^2*(Φ.p : ℕ) :=
    Nat.le_mul_of_pos_right _ Φ.p.pos
  have hb := Nat.le_mul_of_pos_right (Φ.depth*Φ.maxWidth^2*(Φ.p : ℕ)) (Φ.B_pos m)
  have hs : Φ.depth*Φ.maxWidth^2 ≤ Φ.S m := hp.trans hb
  have hh := Nat.mul_le_mul_left 7 hs
  nlinarith only [h, hh]

end Autoformalization.ReLUQuadrature
