module

public import Autoformalization.ReLUQuadrature.MachineFullAdderTemplate

/-! Literal preparation of the NOT-input gate before the original full-adder template. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def compareCellSetup : Program :=
  [.literal 14 1,.literal 9 1,.copy 10 24,.literal 11 0,.copy 24 8]
def compareCellPrefix : Program :=
  compareCellSetup++relocateProgram 5 appendGatePrefix++relocateProgram 12 fullAdderTemplatePrefix

theorem compareCellPrefix_length : compareCellPrefix.length=195 := by
  simp [compareCellPrefix,compareCellSetup,appendGatePrefix,fullAdderTemplatePrefix_length]

def compareCellSetupResult (s : MachineState) : MachineState :=
  { ((((s.write 14 1).write 9 1).write 10 (s.memory 24)).write 11 0).write 24 (s.memory 8) with
    pc:=5,elapsed:=s.elapsed+63+wordLength (s.memory 24)+wordLength (s.memory 8) }

theorem machineSteps_compareCell_setup (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (compareCellPrefix++tail) o 5 s=some (compareCellSetupResult s) := by
  simp [compareCellPrefix,compareCellSetup,compareCellSetupResult,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def compareCellScratch : List ℕ := [8,9,10,11,12,14,24,27,28,29]

theorem not_mem_compareCellScratch (i : ℕ) (hi : 32 ≤ i) : i ∉ compareCellScratch := by
  simp only [compareCellScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

/-- The real NOT gate is appended and its actual new wire is placed in the adder's first input cell. -/
theorem machineSteps_compareCell_not (tail : Program) (o : Oracle) (s : MachineState) (cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hheap : 32 ≤ s.memory 12)
    (hG : s.memory 12+3 ≤ cap) (hn : s.memory 8+1 ≤ cap) (ha : s.memory 24 ≤ cap) :
    ∃ t, machineSteps (compareCellPrefix++tail) o 12 s=some t ∧
      t.pc=12 ∧ t.halted=false ∧ t.memory 8=s.memory 8+1 ∧ t.memory 12=s.memory 12+3 ∧
      t.memory 24=s.memory 8 ∧ t.memory 25=s.memory 25 ∧ t.memory 26=s.memory 26 ∧
      t.input=s.input ∧ t.answer=s.answer ∧ t.outputRev=s.outputRev ∧
      t.queryRev=s.queryRev ∧ t.queriesRev=s.queriesRev ∧
      (∀ i, i ∉ compareCellScratch →
        t.memory i=storeWordsMemory s.memory (s.memory 12) [1,s.memory 24,0] i) ∧
      t.elapsed ≤ s.elapsed+300*wordLength cap := by
  let init := compareCellSetupResult s
  let localFrame := {init with pc:=0}
  let body := appendGateResult localFrame (s.memory 8) (s.memory 12) ⟨1,s.memory 24,0⟩
  have hi := machineSteps_compareCell_setup tail o s hp hh
  have hr := machineSteps_appendGate_from_state [] o localFrame rfl hh rfl hheap
  change machineSteps appendGatePrefix o 7 localFrame=some body at hr
  obtain ⟨elapsed,hrel,hrelCost⟩ := machineSteps_relocate compareCellSetup appendGatePrefix
    (relocateProgram 12 fullAdderTemplatePrefix++tail) 5 rfl o 7 localFrame body hr init.elapsed
  have he : localFrame.relocate 5 init.elapsed=init := rfl
  rw [he] at hrel
  have hrun : machineSteps (compareCellPrefix++tail) o 7 init=some (body.relocate 5 elapsed) := by
    simpa only [compareCellPrefix,List.append_assoc] using hrel
  obtain ⟨hpc,hh',h8,h12,_,_,_,_,_,_,htime⟩ :=
    appendGateResult_frame localFrame (s.memory 8) (s.memory 12) hheap ⟨1,s.memory 24,0⟩
  have hlow (i : ℕ) (hlo : i<32) (h8 : i≠8) (h9 : i≠9) (h10 : i≠10)
      (h11 : i≠11) (h12 : i≠12) (h14 : i≠14) : body.memory i=localFrame.memory i := by
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14,
      storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  refine ⟨body.relocate 5 elapsed,?_,?_,hh',h8,h12,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change machineSteps (compareCellPrefix++tail) o (5+7) s=_
    rw [machineSteps_add,hi,Option.bind_some]
    exact hrun
  · change 5+body.pc=12
    change body.pc=7 at hpc
    omega
  · exact hlow 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hlow 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hlow 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi
    simp only [compareCellScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    obtain ⟨h8,h9,h10,h11,h12,h14,h24,_,_,_⟩ := hi
    change body.memory i=_
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [localFrame,init,compareCellSetupResult,MachineState.write,h9,h10,h11,h14,h24]
  · have hw := wordLength_mono (show s.memory 8 ≤ cap by omega)
    have hav := wordLength_mono ha
    have hpos := wordLength_pos cap
    have hc := appendGateCost_le (s.memory 8) (s.memory 12) ⟨1,s.memory 24,0⟩ cap
      (by omega) (by omega) (by simp; omega) ha (by simp)
    change elapsed+init.elapsed ≤ init.elapsed+body.elapsed+7*(3*wordLength 5) at hrelCost
    change body.elapsed=init.elapsed+appendGateCost (s.memory 8) (s.memory 12) ⟨1,s.memory 24,0⟩ at htime
    rw [show wordLength 5=3 from rfl] at hrelCost
    change elapsed ≤ _
    dsimp only [init,compareCellSetupResult] at hrelCost htime
    omega

end Autoformalization.ReLUQuadrature
