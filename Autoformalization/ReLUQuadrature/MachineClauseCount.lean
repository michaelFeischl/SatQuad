module

public import Autoformalization.ReLUQuadrature.MachineGateRecordsOutput

/-! Count actual gate clauses by scanning the kind cell of each RAM record. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- A fixed loop sums kind+1 for each three-cell gate record. -/
def clauseCountPrefix : Program :=
  [.literal 4 0, .literal 7 1, .literal 8 3,
   .branchZero 6 10, .load 9 5, .add 4 4 9, .add 4 4 7,
   .add 5 5 8, .sub 6 6 7, .jump 3]

def clauseCountState (frame : MachineState) (pc total pointer remaining kind elapsed : ℕ) : MachineState :=
  { frame with
    pc := pc
    memory := fun a => if a=4 then total else if a=5 then pointer else if a=6 then remaining else
      if a=7 then 1 else if a=8 then 3 else if a=9 then kind else frame.memory a
    elapsed := elapsed
    halted := false }

def clauseCountEntry (frame : MachineState) (pointer count : ℕ) : MachineState :=
  { (frame.write 5 pointer).write 6 count with pc := 0, halted := false }

theorem machineSteps_clauseCount_init (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count : ℕ) :
    machineSteps (clauseCountPrefix++tail) oracle 3 (clauseCountEntry frame pointer count) =
      some (clauseCountState frame 3 0 pointer count (frame.memory 9) (frame.elapsed+30)) := by
  simp [machineSteps,machineStep,clauseCountPrefix,clauseCountEntry,clauseCountState,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
    by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all

theorem machineSteps_clauseCount_read (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer count oldKind elapsed : ℕ) (hp : 32 ≤ pointer) :
    machineSteps (clauseCountPrefix++tail) oracle 2
      (clauseCountState frame 3 total pointer (count+1) oldKind elapsed) =
      some (clauseCountState frame 5 total pointer (count+1) (frame.memory pointer)
        (elapsed+28+wordLength (count+1)+wordLength pointer+wordLength (frame.memory pointer))) := by
  simp [machineSteps,machineStep,clauseCountPrefix,clauseCountState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,
    show pointer ≠ 4 by omega,show pointer ≠ 5 by omega,show pointer ≠ 6 by omega,
    show pointer ≠ 7 by omega,show pointer ≠ 8 by omega,show pointer ≠ 9 by omega]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all
  · omega

theorem machineSteps_clauseCount_advance (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer count kind elapsed : ℕ) :
    machineSteps (clauseCountPrefix++tail) oracle 5
      (clauseCountState frame 5 total pointer (count+1) kind elapsed) =
      some (clauseCountState frame 3 (total+kind+1) (pointer+3) count kind
        (elapsed+89+wordLength total+wordLength kind+wordLength (total+kind)+
          wordLength pointer+wordLength (count+1))) := by
  simp [machineSteps,machineStep,clauseCountPrefix,clauseCountState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all
  · omega

theorem machineSteps_clauseCount_exit (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer kind elapsed : ℕ) :
    machineSteps (clauseCountPrefix++tail) oracle 1
      (clauseCountState frame 3 total pointer 0 kind elapsed) =
      some (clauseCountState frame 10 total pointer 0 kind (elapsed+15)) := by
  simp [machineSteps,machineStep,clauseCountPrefix,clauseCountState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]

/-- Every summand is read from real RAM; the remaining record cells are left untouched. -/
theorem machineSteps_clauseCount_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer count oldKind elapsed N : ℕ) (hp : 32 ≤ pointer)
    (hc : count+1 ≤ N) (hptr : pointer ≤ N) (ht : total+frame.memory pointer ≤ N) :
    ∃ e,
      machineSteps (clauseCountPrefix++tail) oracle 7
        (clauseCountState frame 3 total pointer (count+1) oldKind elapsed) =
        some (clauseCountState frame 3 (total+frame.memory pointer+1) (pointer+3) count
          (frame.memory pointer) e) ∧
      e ≤ elapsed+200*wordLength N := by
  refine ⟨(elapsed+28+wordLength (count+1)+wordLength pointer+wordLength (frame.memory pointer))+89+
    wordLength total+wordLength (frame.memory pointer)+wordLength (total+frame.memory pointer)+
    wordLength pointer+wordLength (count+1),?_,?_⟩
  · rw [show 7=2+5 from rfl,machineSteps_add,machineSteps_clauseCount_read _ _ _ _ _ _ _ _ hp,
      Option.bind_some,machineSteps_clauseCount_advance]
  · have h1 := wordLength_mono hc
    have h2 := wordLength_mono hptr
    have h3 := wordLength_mono ht
    have h4 := wordLength_mono (show total ≤ N by omega)
    have h5 := wordLength_mono (show frame.memory pointer ≤ N by omega)
    have h6 := wordLength_pos N
    omega

/-- The sum is accumulated from the actual kind cells, with no writes to the record heap. -/
theorem machineSteps_clauseCount_records (tail : Program) (oracle : Oracle) (frame : MachineState)
    (rs : List GateRecord) (total pointer oldKind elapsed N : ℕ)
    (hp : 32 ≤ pointer) (hpcap : pointer+3*rs.length ≤ N)
    (htcap : total+(rs.map fun r => r.kind+1).sum ≤ N)
    (hmem : gateRecordsAt frame.memory pointer rs) :
    ∃ e kind,
      machineSteps (clauseCountPrefix++tail) oracle (7*rs.length+1)
        (clauseCountState frame 3 total pointer rs.length oldKind elapsed) =
        some (clauseCountState frame 10 (total+(rs.map fun r => r.kind+1).sum)
          (pointer+3*rs.length) 0 kind e) ∧
      e ≤ elapsed+200*rs.length*wordLength N+15 := by
  induction rs generalizing total pointer oldKind elapsed with
  | nil =>
    refine ⟨elapsed+15,oldKind,?_,by simp⟩
    simpa using machineSteps_clauseCount_exit tail oracle frame total pointer oldKind elapsed
  | cons r rs ih =>
    rcases hmem with ⟨hkind,ha,hb,htail⟩
    have hp' : pointer+3* (rs.length+1) ≤ N := by simpa only [List.length_cons] using hpcap
    have ht' : total+(r.kind+1+(rs.map fun r => r.kind+1).sum) ≤ N := by
      simpa only [List.map_cons,List.sum_cons] using htcap
    obtain ⟨eHead,hhead,chead⟩ := machineSteps_clauseCount_one tail oracle frame total pointer
      rs.length oldKind elapsed N hp (by omega) (by omega) (by rw [hkind]; omega)
    rw [hkind] at hhead
    obtain ⟨e,kind,hrun,hcost⟩ := ih (total+r.kind+1) (pointer+3) r.kind eHead
      (by omega) (by omega) (by omega) htail
    refine ⟨e,kind,?_,?_⟩
    · rw [List.length_cons,show 7*(rs.length+1)+1=7+(7*rs.length+1) by omega,
        machineSteps_add,hhead,Option.bind_some]
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc,Nat.mul_add,Nat.mul_one,
        Nat.add_left_comm,Nat.add_comm] using hrun
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul]
      omega

/-- Actual typed-chain clause count, with its memory input obligation made explicit. -/
theorem machineSteps_clauseCount_chain (tail : Program) (oracle : Oracle) (frame : MachineState)
    {m n : ℕ} (chain : GateChain m n) (pointer N : ℕ) (hp : 32 ≤ pointer)
    (hpcap : pointer+chain.ramWords.length ≤ N)
    (hmem : ∀ i : Fin chain.ramWords.length,
      frame.memory (pointer+i.val)=chain.ramWords[i.val]) :
    ∃ e kind,
      machineSteps (clauseCountPrefix++tail) oracle (7*chain.gateCount+4)
        (clauseCountEntry frame pointer chain.gateCount) =
        some (clauseCountState frame 10 chain.toCNF.clauses.size
          (pointer+chain.ramWords.length) 0 kind e) ∧
      e ≤ frame.elapsed+200*chain.gateCount*wordLength N+45 := by
  have hstored := gateRecordsAt_of_words frame.memory pointer chain.records hmem
  have hcount' : (chain.records.map fun r => r.kind+1).sum ≤ N := by
    change chain.recordClauseCount ≤ N
    rw [chain.recordClauseCount_eq]
    have hcount : 3*chain.gateCount ≤ N := by rw [chain.ramWords_length] at hpcap; omega
    exact (chain.toCNF_numClauses_le).trans hcount
  obtain ⟨e,kind,hrun,hcost⟩ := machineSteps_clauseCount_records tail oracle frame chain.records
    0 pointer (frame.memory 9) (frame.elapsed+30) N hp
    (by simpa only [chain.records_length,chain.ramWords_length] using hpcap)
    (by simpa using hcount') hstored
  simp only [chain.records_length,Nat.zero_add] at hrun hcost
  change machineSteps _ _ _ _ = some (clauseCountState _ _ chain.recordClauseCount _ _ _ _) at hrun
  rw [chain.recordClauseCount_eq,← chain.ramWords_length] at hrun
  refine ⟨e,kind,?_,by omega⟩
  rw [show 7*chain.gateCount+4=3+(7*chain.gateCount+1) by omega,machineSteps_add,
    machineSteps_clauseCount_init,Option.bind_some,hrun]

/-- The clause total is in register4; all data records and surrounding state remain unchanged. -/
theorem machineSteps_clauseCount_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    {m n : ℕ} (chain : GateChain m n) (pointer N : ℕ) (hp : 32 ≤ pointer)
    (hpcap : pointer+chain.ramWords.length ≤ N)
    (hmem : ∀ i : Fin chain.ramWords.length,
      frame.memory (pointer+i.val)=chain.ramWords[i.val]) :
    ∃ result,
      machineSteps (clauseCountPrefix++tail) oracle (7*chain.gateCount+4)
        (clauseCountEntry frame pointer chain.gateCount) = some result ∧
      result.pc=10 ∧ result.halted=false ∧ result.memory 4=chain.toCNF.clauses.size ∧
      result.memory 5=pointer+chain.ramWords.length ∧ result.memory 6=0 ∧
      result.input=frame.input ∧ result.answer=frame.answer ∧ result.outputRev=frame.outputRev ∧
      result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      (∀ a, a<4 ∨ 9<a → result.memory a=frame.memory a) ∧
      result.elapsed ≤ frame.elapsed+200*chain.gateCount*wordLength N+45 := by
  obtain ⟨e,kind,hrun,hcost⟩ := machineSteps_clauseCount_chain tail oracle frame chain pointer N hp
    hpcap hmem
  refine ⟨_,hrun,?_⟩
  simp [clauseCountState]
  constructor
  · intro a ha
    simp [show a ≠ 4 by omega,show a ≠ 5 by omega,show a ≠ 6 by omega,
      show a ≠ 7 by omega,show a ≠ 8 by omega,show a ≠ 9 by omega]
  · exact hcost

/-- The entry wrapper adds no initialization when its actual control cells are already prepared. -/
theorem clauseCountEntry_eq (frame : MachineState) (pointer count : ℕ)
    (hpc : frame.pc=0) (hh : frame.halted=false)
    (hp : frame.memory 5=pointer) (hc : frame.memory 6=count) :
    clauseCountEntry frame pointer count=frame := by
  cases frame
  simp_all [clauseCountEntry,MachineState.write]
  funext a
  by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> simp_all

end Autoformalization.ReLUQuadrature
