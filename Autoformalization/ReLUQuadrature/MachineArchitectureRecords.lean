module

public import Autoformalization.ReLUQuadrature.NetworkRecords

/-! Literal record boundaries used by the executable architecture scan. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem Layer.tagged_parameterWords_length {p n w : ℕ+} (A : Layer p n w) (tag : ℕ) :
    (tag::A.parameterWords).length=3+2*(w : ℕ)*((n : ℕ)+1) := by
  rw [List.length_cons,A.parameterWords_length]
  ring

namespace Layers

def architecturePrefixLength {p n : ℕ+} : Layers p n → ℕ
  | .output _ => 0
  | .hidden _ A tail => (1::A.parameterWords).length+tail.architecturePrefixLength

theorem parameterWords_pos {p n : ℕ+} (N : Layers p n) : 0 < N.parameterWords.length := by
  cases N  <;> simp [parameterWords]

theorem architecturePrefixLength_lt {p n : ℕ+} (N : Layers p n) :
    N.architecturePrefixLength < N.parameterWords.length := by
  induction N with
  | output A => exact parameterWords_pos _
  | hidden w A tail ih =>
    simp only [architecturePrefixLength,parameterWords,List.length_cons,List.length_append] at *
    omega

theorem architecture_ram_output {p n : ℕ+} (A : Layer p n 1) (memory : ℕ→ℕ) (base : ℕ)
    (h : ∀ i : Fin (Layers.output A).parameterWords.length,
      memory (base+i.val)=(Layers.output A).parameterWords[i.val]) : memory base=0 := by
  simpa [parameterWords] using h ⟨0,parameterWords_pos _⟩

theorem architecture_ram_hidden {p n w : ℕ+} (A : Layer p n w) (tail : Layers p w)
    (memory : ℕ→ℕ) (base : ℕ)
    (h : ∀ i : Fin (Layers.hidden w A tail).parameterWords.length,
      memory (base+i.val)=(Layers.hidden w A tail).parameterWords[i.val]) :
    memory base=1 ∧ memory (base+1)=(n : ℕ) ∧ memory (base+2)=(w : ℕ) ∧
    ∀ i : Fin tail.parameterWords.length,
      memory (base+(1::A.parameterWords).length+i.val)=tail.parameterWords[i.val] := by
  have h0 := h ⟨0,by simp [parameterWords]⟩
  have h1 := h ⟨1,by simp [parameterWords,Layer.parameterWords]⟩
  have h2 := h ⟨2,by simp [parameterWords,Layer.parameterWords]⟩
  refine ⟨by simpa [parameterWords] using h0,
    by simpa [parameterWords,Layer.parameterWords] using h1,
    by simpa [parameterWords,Layer.parameterWords] using h2,?_⟩
  intro i
  have he : (Layers.hidden w A tail).parameterWords=(1::A.parameterWords)++tail.parameterWords := rfl
  have hbound : (1::A.parameterWords).length+i.val < (Layers.hidden w A tail).parameterWords.length := by
    rw [he,List.length_append]
    omega
  have hi := h ⟨(1::A.parameterWords).length+i.val,hbound⟩
  simpa only [he,List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    Nat.add_assoc] using hi

end Layers
end Autoformalization.ReLUQuadrature
