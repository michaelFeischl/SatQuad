module

public import Autoformalization.ReLUQuadrature.BitVectors
public import Mathlib.Data.Fin.Tuple.Basic

/-! Decomposition and bounds for the frozen most-significant-bit-first words. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem bitsValue_zero (b : Fin 0 → Bool) : bitsValue b = 0 := by
  simp [bitsValue]

/-- The first word bit has weight two to the length of the remaining tail. -/
theorem bitsValue_succ {k : ℕ} (b : Fin (k + 1) → Bool) :
    bitsValue b = (b 0).toNat * 2 ^ k + bitsValue (fun i : Fin k => b i.succ) := by
  unfold bitsValue
  rw [Fin.sum_univ_succ]
  congr 1
  · cases b 0 <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    congr 1
    simp only [Fin.val_succ]
    omega

theorem bitsValue_cons {k : ℕ} (head : Bool) (tail : Fin k → Bool) :
    bitsValue (Fin.cons head tail) = head.toNat * 2 ^ k + bitsValue tail := by
  rw [bitsValue_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Appending a least significant bit doubles the prefix value and adds that bit. -/
theorem bitsValue_snoc {k : ℕ} (initial : Fin k → Bool) (last : Bool) :
    bitsValue (Fin.snoc initial last) = 2 * bitsValue initial + last.toNat := by
  unfold bitsValue
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    cases hi : initial i
    · simp
    · simp only [↓reduceIte]
      have he : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by omega
      rw [he, pow_succ]
      omega
  · cases last <;> simp

/-- Natural comparison is lexicographic in the most significant bit. -/
theorem bitsValue_lt_iff {k : ℕ} (a b : Fin (k + 1) → Bool) :
    bitsValue a < bitsValue b ↔
      (a 0 = false ∧ b 0 = true) ∨
      (a 0 = b 0 ∧ bitsValue (fun i : Fin k => a i.succ) <
        bitsValue (fun i : Fin k => b i.succ)) := by
  rw [bitsValue_succ a, bitsValue_succ b]
  have ha := bitsValue_lt_two_pow (fun i : Fin k => a i.succ)
  have hb := bitsValue_lt_two_pow (fun i : Fin k => b i.succ)
  cases a 0 <;> cases b 0 <;> simp_all
  all_goals omega

end Autoformalization.ReLUQuadrature
