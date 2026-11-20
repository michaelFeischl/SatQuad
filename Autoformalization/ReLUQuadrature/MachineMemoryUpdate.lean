module

public import Autoformalization.ReLUQuadrature.MachineMemory

/-! Exact finite RAM rewrites for replacing a carry segment inside an existing bit array. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- Writing data already present in every addressed cell is exactly the identity memory function. -/
theorem storeWordsMemory_eq_self_of_get (memory : ℕ → ℕ) (base : ℕ) (xs : List ℕ)
    (h : ∀ i : Fin xs.length, memory (base+i.val)=xs[i.val]) :
    storeWordsMemory memory base xs=memory := by
  induction xs generalizing memory base with
  | nil => rfl
  | cons x xs ih =>
    have h0 : memory base=x := by simpa using h ⟨0,by simp⟩
    have hm : (fun a => if a=base then x else memory a)=memory := by
      funext a
      by_cases ha : a=base <;> simp_all
    rw [storeWordsMemory,hm]
    apply ih
    intro i
    have hv := h ⟨i.val+1,by simp only [List.length_cons]; omega⟩
    simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv

/-- Equal-length patches alter no memory outside their common interval, even after a shared suffix write. -/
theorem storeWordsMemory_middle_outside (memory : ℕ → ℕ) (base : ℕ)
    (initial oldPatch newPatch final : List ℕ) (hlen : oldPatch.length=newPatch.length)
    (a : ℕ) (hout : a<base+initial.length ∨ base+initial.length+newPatch.length ≤ a) :
    storeWordsMemory memory base (initial++oldPatch++final) a=
      storeWordsMemory memory base (initial++newPatch++final) a := by
  rw [storeWordsMemory_append,storeWordsMemory_append,storeWordsMemory_append,storeWordsMemory_append]
  simp only [List.length_append,hlen]
  apply storeWordsMemory_congr_at
  rw [storeWordsMemory_outside _ _ oldPatch a (by simpa only [hlen] using hout),
    storeWordsMemory_outside _ _ newPatch a hout]

/-- Overwriting a middle interval gives exactly the full array with that same-length segment replaced. -/
theorem storeWordsMemory_replace_middle (memory : ℕ → ℕ) (base : ℕ)
    (initial oldPatch newPatch final : List ℕ) (hlen : oldPatch.length=newPatch.length) :
    storeWordsMemory (storeWordsMemory memory base (initial++oldPatch++final))
      (base+initial.length) newPatch=
      storeWordsMemory memory base (initial++newPatch++final) := by
  funext a
  by_cases hout : a<base+initial.length ∨ base+initial.length+newPatch.length ≤ a
  · rw [storeWordsMemory_outside _ _ _ a hout]
    exact storeWordsMemory_middle_outside memory base initial oldPatch newPatch final hlen a hout
  · have hi : a-(base+initial.length)<newPatch.length := by omega
    let i : Fin newPatch.length := ⟨a-(base+initial.length),hi⟩
    have ha : base+initial.length+i.val=a := by dsimp only [i]; omega
    rw [← ha,storeWordsMemory_get]
    rw [storeWordsMemory_append,storeWordsMemory_append]
    rw [storeWordsMemory_outside _ _ final _ (Or.inl (by simp only [List.length_append]; omega))]
    exact (storeWordsMemory_get _ _ newPatch i).symm

/-- Exact cell access inside a concrete middle segment of a larger RAM array. -/
theorem storeWordsMemory_get_middle (memory : ℕ → ℕ) (base : ℕ)
    (initial patch final : List ℕ) (i : Fin patch.length) :
    storeWordsMemory memory base (initial++patch++final) (base+initial.length+i.val)=patch[i.val] := by
  rw [storeWordsMemory_append,storeWordsMemory_append]
  rw [storeWordsMemory_outside _ _ final _ (Or.inl (by simp only [List.length_append]; omega))]
  exact storeWordsMemory_get _ _ patch i

end Autoformalization.ReLUQuadrature
