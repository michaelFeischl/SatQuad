module

public import Autoformalization.ReLUQuadrature.MachineComparatorSteps

/-! Exact RAM and control invariants for the low-first source comparator loop. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def comparatorScratch : List ℕ := [4,5,7,8,9,10,11,12,14,21,22,24,25,26,27,28,29]

theorem not_mem_comparatorScratch (i : ℕ) (hi : 32 ≤ i) : i ∉ comparatorScratch := by
  simp only [comparatorScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem comparatorScratch_not_mem_cell (i : ℕ) (hi : i ∉ comparatorScratch) : i ∉ compareCellScratch := by
  simp only [comparatorScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  simp only [compareCellScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

def compareWordRecords (k n : ℕ) (left right : Fin k → ℕ) (carry : ℕ) : List ℕ :=
  (compareRecordList k n left right carry).flatMap GateRecord.words

theorem compareWordRecords_length (k n : ℕ) (left right : Fin k → ℕ) (carry : ℕ) :
    (compareWordRecords k n left right carry).length=51*k := compareRecordList_words_length k n left right carry

theorem compareWordRecords_succ (k n : ℕ) (left right : Fin (k+1) → ℕ) (carry : ℕ) :
    compareWordRecords (k+1) n left right carry=
      compareWordRecords k n (fun i => left i.succ) (fun i => right i.succ) carry ++
      (BooleanCircuit.headCompareCell.chain.spliceRecords (n+17*k)
        ![left 0,right 0,compareCarryIndex k n carry]).flatMap GateRecord.words := by
  rw [compareWordRecords,compareRecordList,List.flatMap_append]
  rfl

def comparatorIterationWords (s : MachineState) : List ℕ :=
  (BooleanCircuit.headCompareCell.chain.spliceRecords (s.memory 8)
    ![s.memory (s.memory 4-1),s.memory (s.memory 5-1),s.memory 21]).flatMap GateRecord.words

theorem comparatorPrepareResult_words (s : MachineState) :
    compareCellWords (comparatorPrepareResult s)=comparatorIterationWords s := by
  simp [compareCellWords,comparatorIterationWords,comparatorPrepareResult,MachineState.write]

theorem comparatorIterationWords_length (s : MachineState) : (comparatorIterationWords s).length=51 := by
  rw [← comparatorPrepareResult_words,compareCellWords_length]

structure ComparatorIterationPost (before after : MachineState) : Prop where
  pc_eq : after.pc=13
  halted_eq : after.halted=false
  left_eq : after.memory 4=before.memory 4-1
  right_eq : after.memory 5=before.memory 5-1
  count_eq : after.memory 7=before.memory 7-1
  wire_eq : after.memory 8=before.memory 8+17
  pointer_eq : after.memory 12=before.memory 12+51
  carry_eq : after.memory 21=before.memory 8+16
  one_eq : after.memory 22=1
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i ∉ comparatorScratch →
    after.memory i=storeWordsMemory before.memory (before.memory 12) (comparatorIterationWords before) i

theorem ComparatorIterationPost.heap {s r : MachineState} (h : ComparatorIterationPost s r)
    (hG : 32 ≤ s.memory 12) (i : Fin (comparatorIterationWords s).length) :
    r.memory (s.memory 12+i.val)=(comparatorIterationWords s)[i.val] := by
  rw [h.memory_eq _ (not_mem_comparatorScratch _ (by omega)),storeWordsMemory_get]

theorem ComparatorIterationPost.outside {s r : MachineState} (h : ComparatorIterationPost s r)
    (i : ℕ) (hi : i ∉ comparatorScratch) (hout : i<s.memory 12 ∨ s.memory 12+51 ≤ i) :
    r.memory i=s.memory i := by
  rw [h.memory_eq i hi,storeWordsMemory_outside _ _ _ _ (by simpa only [comparatorIterationWords_length] using hout)]

structure ComparatorPartialPost (before after : MachineState) (k extra L R G n : ℕ)
    (left right : Fin k → ℕ) (carry : ℕ) : Prop where
  pc_eq : after.pc=13
  halted_eq : after.halted=false
  left_eq : after.memory 4=L
  right_eq : after.memory 5=R
  count_eq : after.memory 7=extra
  wire_eq : after.memory 8=n+17*k
  pointer_eq : after.memory 12=G+51*k
  carry_eq : after.memory 21=compareCarryIndex k n carry
  one_eq : after.memory 22=1
  records_eq : ∀ i (hi : i<(compareWordRecords k n left right carry).length),
    after.memory (G+i)=(compareWordRecords k n left right carry)[i]
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i ∉ comparatorScratch → (i<G ∨ G+51*k ≤ i) → after.memory i=before.memory i

/-- The source MSB cell is appended after every lower-bit cell, preserving the exact earlier RAM prefix. -/
theorem ComparatorPartialPost.succ {s mid r : MachineState} {k extra L R G n carry : ℕ}
    {left right : Fin (k+1) → ℕ}
    (low : ComparatorPartialPost s mid k (extra+1) (L+1) (R+1) G n
      (fun i => left i.succ) (fun i => right i.succ) carry)
    (step : ComparatorIterationPost mid r) (hG : 32 ≤ G)
    (hL : mid.memory L=left 0) (hR : mid.memory R=right 0) :
    ComparatorPartialPost s r (k+1) extra L R G n left right carry := by
  have hwords : comparatorIterationWords mid=
      (BooleanCircuit.headCompareCell.chain.spliceRecords (n+17*k)
        ![left 0,right 0,compareCarryIndex k n carry]).flatMap GateRecord.words := by
    simp only [comparatorIterationWords,low.wire_eq,low.left_eq,low.right_eq,
      Nat.add_sub_cancel,low.carry_eq,hL,hR]
  have hc : compareWordRecords (k+1) n left right carry=
      compareWordRecords k n (fun i => left i.succ) (fun i => right i.succ) carry ++ comparatorIterationWords mid := by
    rw [compareWordRecords_succ,hwords]
  refine ⟨step.pc_eq,step.halted_eq,?_,?_,?_,?_,?_,?_,step.one_eq,?_,
    step.input_eq.trans low.input_eq,step.answer_eq.trans low.answer_eq,
    step.output_eq.trans low.output_eq,step.query_eq.trans low.query_eq,
    step.history_eq.trans low.history_eq,?_⟩
  · rw [step.left_eq,low.left_eq,Nat.add_sub_cancel]
  · rw [step.right_eq,low.right_eq,Nat.add_sub_cancel]
  · rw [step.count_eq,low.count_eq,Nat.add_sub_cancel]
  · rw [step.wire_eq,low.wire_eq]; omega
  · rw [step.pointer_eq,low.pointer_eq]; omega
  · rw [step.carry_eq,low.wire_eq,compareCarryIndex_succ]
  · intro i hi
    simp only [hc] at hi ⊢
    by_cases hlow : i<(compareWordRecords k n (fun j => left j.succ) (fun j => right j.succ) carry).length
    · rw [List.getElem_append_left hlow]
      have hi51 : i<51*k := by simpa only [compareWordRecords_length] using hlow
      rw [step.outside _ (not_mem_comparatorScratch _ (by omega)) (by rw [low.pointer_eq]; left; omega)]
      exact low.records_eq i hlow
    · rw [List.getElem_append_right (by omega)]
      have his : i-51*k<(comparatorIterationWords mid).length := by
        simp only [List.length_append,compareWordRecords_length] at hi hlow ⊢
        omega
      have he := step.heap (by rw [low.pointer_eq]; omega) ⟨i-51*k,his⟩
      simp only [low.pointer_eq,compareWordRecords_length] at he ⊢
      have hindex : G+51*k+(i-51*k)=G+i := by
        have hi51 : 51*k ≤ i := by simpa only [compareWordRecords_length] using Nat.le_of_not_gt hlow
        omega
      rw [hindex] at he
      exact he
  · intro i hi hout
    rw [step.outside i hi (by rw [low.pointer_eq]; omega)]
    exact low.memory_eq i hi (by omega)

end Autoformalization.ReLUQuadrature
