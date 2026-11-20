module

public import Autoformalization.ReLUQuadrature.MachineStoreWords

/-! Exact composition and frame rules for the concrete contiguous RAM writes. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem storeWordsMemory_append (memory : ℕ → ℕ) (base : ℕ) (xs ys : List ℕ) :
    storeWordsMemory memory base (xs++ys) =
      storeWordsMemory (storeWordsMemory memory base xs) (base+xs.length) ys := by
  induction xs generalizing memory base with
  | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero, storeWordsMemory]
  | cons x xs ih =>
    simp only [List.cons_append, storeWordsMemory, List.length_cons]
    rw [ih]
    congr 1
    omega

/-- Every untouched original value is used only at its own address. -/
theorem storeWordsMemory_congr_at (memory other : ℕ → ℕ) (base : ℕ) (xs : List ℕ)
    (a : ℕ) (h : memory a = other a) :
    storeWordsMemory memory base xs a = storeWordsMemory other base xs a := by
  induction xs generalizing memory other base with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    split <;> simp_all

/-- An update outside the written interval commutes with all actual data writes. -/
theorem storeWordsMemory_update_outside (memory : ℕ → ℕ) (base : ℕ) (xs : List ℕ)
    (a value : ℕ) (ha : a < base ∨ base+xs.length ≤ a) :
    storeWordsMemory (fun i => if i=a then value else memory i) base xs =
      fun i => if i=a then value else storeWordsMemory memory base xs i := by
  funext i
  by_cases hi : i=a
  · subst i
    rw [storeWordsMemory_outside _ base xs a ha]
    simp only [↓reduceIte]
  · simp only [hi, ↓reduceIte]
    apply storeWordsMemory_congr_at
    simp only [hi, ↓reduceIte]

/-- Rewriting the same concrete data interval is idempotent, with all outside memory retained. -/
theorem storeWordsMemory_idempotent (memory : ℕ → ℕ) (base : ℕ) (xs : List ℕ) :
    storeWordsMemory (storeWordsMemory memory base xs) base xs = storeWordsMemory memory base xs := by
  funext a
  by_cases ha : a < base ∨ base+xs.length ≤ a
  · exact storeWordsMemory_outside _ base xs a ha
  · have hb : base ≤ a := by omega
    have hbound : a-base < xs.length := by omega
    let i : Fin xs.length := ⟨a-base, hbound⟩
    have he : base+i.val=a := by dsimp only [i]; omega
    rw [← he, storeWordsMemory_get, storeWordsMemory_get]

end Autoformalization.ReLUQuadrature
