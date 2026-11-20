module

public import Autoformalization.ReLUQuadrature.MachineNegateWordSteps

/-! Exact RAM phase decomposition and caller-visible state for the source negation generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem negateWordRecords_phases (B n : ℕ) (inputs : Fin B → ℕ) :
    negateWordRecords B n inputs=notWordRecords B inputs++[0,0,0,0,1,0]++
      ([0,0,0]++rippleWordRecords B (n+B+2+1) (fun i => n+i.val)
        (fun i => n+B+(signedBits B 1 i).toNat) (n+B+2)) := by
  simp only [negateWordRecords,negateRecordList,notWordRecords,rippleWordRecords,List.flatMap_append,
    List.flatMap_cons,GateRecord.words,List.cons_append,List.nil_append,List.append_assoc,
    Nat.add_assoc]

structure NegateWordPost (before after : MachineState) (B L T U O G n : ℕ)
    (inputs : Fin B → ℕ) : Prop where
  pc_eq : after.pc=266
  halted_eq : after.halted=false
  wire_eq : after.memory 8=n+17*B+3
  pointer_eq : after.memory 12=G+51*B+9
  records_eq : ∀ i (hi : i<(negateWordRecords B n inputs).length),
    after.memory (G+i)=(negateWordRecords B n inputs)[i]
  outputs_eq : ∀ i : Fin B, after.memory (O+i.val)=n+B+3+16*(B-1-i.val)+13
  input_table_eq : ∀ i : Fin B, after.memory (L+i.val)=inputs i
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  metadata_eq : ∀ i∈[19,20,23,30,31], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉negateScratch → (i<G ∨ G+51*B+9 ≤ i) → (i<T ∨ T+B ≤ i) →
    (i<U ∨ U+B ≤ i) → (i<O ∨ O+B ≤ i) → after.memory i=before.memory i

/-- The three disjoint chronological record ranges give the exact existing source suffix. -/
theorem negateWordRecords_of_phases (B G n : ℕ) (inputs : Fin B → ℕ) (memory : ℕ→ℕ)
    (hnot : ∀ i (hi : i<(notWordRecords B inputs).length), memory (G+i)=(notWordRecords B inputs)[i])
    (hone : ∀ i : Fin 6, memory (G+3*B+i.val)=([0,0,0,0,1,0] : List ℕ)[i.val])
    (hadd : ∀ i (hi : i<([0,0,0]++rippleWordRecords B (n+B+2+1) (fun i => n+i.val)
        (fun i => n+B+(signedBits B 1 i).toNat) (n+B+2)).length),
      memory (G+3*B+6+i)=([0,0,0]++rippleWordRecords B (n+B+2+1) (fun i => n+i.val)
        (fun i => n+B+(signedBits B 1 i).toNat) (n+B+2))[i]) :
    ∀ i (hi : i<(negateWordRecords B n inputs).length), memory (G+i)=(negateWordRecords B n inputs)[i] := by
  intro i hi
  have hiTotal : i<51*B+9 := by simpa only [negateWordRecords_length] using hi
  simp only [negateWordRecords_phases,List.append_assoc] at hi ⊢
  by_cases hfirst : i<(notWordRecords B inputs).length
  · rw [List.getElem_append_left hfirst]
    exact hnot i hfirst
  · rw [List.getElem_append_right (by omega)]
    simp only [notWordRecords_length] at hfirst ⊢
    by_cases hsecond : i-3*B<6
    · rw [List.getElem_append_left hsecond]
      have h := hone ⟨i-3*B,hsecond⟩
      have ha : G+3*B+(i-3*B)=G+i := by omega
      rw [ha] at h
      exact h
    · rw [List.getElem_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
      have hi' : i-3*B-6<([0,0,0]++rippleWordRecords B (n+B+2+1) (fun i => n+i.val)
          (fun i => n+B+(signedBits B 1 i).toNat) (n+B+2)).length := by
        simp only [List.length_append,List.length_cons,List.length_nil,rippleWordRecords_length]
        omega
      have h := hadd (i-3*B-6) hi'
      have ha : G+3*B+6+(i-3*B-6)=G+i := by omega
      rw [ha] at h
      exact h

theorem negateInitResult_memory (s : MachineState) (i : ℕ) (hi : i∉negateScratch) :
    (negateInitResult s).memory i=s.memory i := by
  have h4 : i ≠ 4 := by intro he; subst i; exact hi (by decide)
  have h5 : i ≠ 5 := by intro he; subst i; exact hi (by decide)
  have h6 : i ≠ 6 := by intro he; subst i; exact hi (by decide)
  simp [negateInitResult,MachineState.write,h4,h5,h6]

theorem negateOneResult_memory (s : MachineState) (i : ℕ) (hi : i∉negateScratch) :
    (negateOneResult s).memory i=s.memory i := by
  have h4 : i ≠ 4 := by intro he; subst i; exact hi (by decide)
  have h5 : i ≠ 5 := by intro he; subst i; exact hi (by decide)
  simp [negateOneResult,MachineState.write,h4,h5]

theorem negateAddResult_memory (s : MachineState) (i : ℕ) (hi : i∉negateScratch) :
    (negateAddResult s).memory i=s.memory i := by
  have h4 : i ≠ 4 := by intro he; subst i; exact hi (by decide)
  have h5 : i ≠ 5 := by intro he; subst i; exact hi (by decide)
  have h6 : i ≠ 6 := by intro he; subst i; exact hi (by decide)
  have h7 : i ≠ 7 := by intro he; subst i; exact hi (by decide)
  simp [negateAddResult,MachineState.write,h4,h5,h6,h7]

theorem negate_metadata_indices (i : ℕ) (hi : i∈[19,20,23,30,31]) : i∉negateScratch ∧ i<32 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide

end Autoformalization.ReLUQuadrature
