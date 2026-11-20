module

public import Autoformalization.ReLUQuadrature.BitWordLemmas
public import Autoformalization.ReLUQuadrature.CircuitComposition

import Init.Omega

/-! Literal zero-gate slices of the source's most-significant-bit-first words. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Split a word into its high prefix and low suffix without changing its MSB convention. -/
theorem bitsValue_split {p q : ℕ} (b : Fin (p + q) → Bool) :
    bitsValue b = bitsValue (fun i : Fin p => b (i.castAdd q)) * 2 ^ q +
      bitsValue (fun i : Fin q => b (i.natAdd p)) := by
  unfold bitsValue
  rw [Fin.sum_univ_add, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have he : p + q - 1 - i.val = (p - 1 - i.val) + q := by have := i.isLt; omega
    simp only [Fin.val_castAdd, he, pow_add]
    rw [ite_mul, zero_mul]
  · apply Finset.sum_congr rfl
    intro i _
    have he : p + q - 1 - (p + i.val) = q - 1 - i.val := by omega
    simp only [Fin.val_natAdd, he]

/-- The k bits above r low bits, when the total word has p additional high bits. -/
theorem bitsValue_middle {p k r : ℕ} (b : Fin (p + k + r) → Bool) :
    bitsValue (fun i : Fin k => b ((i.natAdd p).castAdd r)) =
      (bitsValue b / 2 ^ r) % 2 ^ k := by
  have hlow := bitsValue_lt_two_pow (fun i : Fin r => b (i.natAdd (p + k)))
  have hmid := bitsValue_lt_two_pow (fun i : Fin k => b ((i.natAdd p).castAdd r))
  rw [bitsValue_split b]
  rw [Nat.mul_comm (bitsValue (fun i : Fin (p + k) => b (i.castAdd r))) (2 ^ r),
    Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt hlow, Nat.add_zero]
  rw [bitsValue_split (fun i : Fin (p + k) => b (i.castAdd r))]
  simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt hmid]

/-- Select k MSB-ordered wires after dropping r low bits and all higher unused bits. -/
def sliceBits (B k r : ℕ) (h : k + r ≤ B) (input : Fin B → Bool) : Fin k → Bool :=
  fun i => input ⟨B - (r + k) + i.val, by have := i.isLt; omega⟩

/-- The literal slice computes exactly right shift followed by width truncation. -/
theorem bitsValue_sliceBits (B k r : ℕ) (h : k + r ≤ B) (input : Fin B → Bool) :
    bitsValue (sliceBits B k r h input) = (bitsValue input / 2 ^ r) % 2 ^ k := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, B = p + k + r := ⟨B - (k + r), by omega⟩
  subst B
  rw [← bitsValue_middle input]
  apply congrArg bitsValue
  funext i
  apply congrArg input
  apply Fin.ext
  change p + k + r - (r + k) + i.val = p + i.val
  omega

namespace BooleanCircuit

/-- A slice is only a projection of existing primary inputs and introduces no gates. -/
def slice (B k r : ℕ) (h : k + r ≤ B) : BooleanCircuit B k :=
  project (fun i => ⟨B - (r + k) + i.val, by have := i.isLt; omega⟩)

theorem eval_slice (B k r : ℕ) (h : k + r ≤ B) (input : Fin B → Bool) :
    (slice B k r h).eval input = sliceBits B k r h input := rfl

theorem slice_gateCount (B k r : ℕ) (h : k + r ≤ B) :
    (slice B k r h).gateCount = 0 := rfl

theorem bitsValue_eval_slice (B k r : ℕ) (h : k + r ≤ B) (input : Fin B → Bool) :
    bitsValue ((slice B k r h).eval input) = (bitsValue input / 2 ^ r) % 2 ^ k :=
  bitsValue_sliceBits B k r h input

end BooleanCircuit

end Autoformalization.ReLUQuadrature
