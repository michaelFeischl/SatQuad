module

public import Autoformalization.ReLUQuadrature.MachineAppendGate
public import Autoformalization.ReLUQuadrature.MachineRippleLoop
public import Autoformalization.ReLUQuadrature.ConstantGateRecords

/-! Actual false-carry setup and append before the existing ripple generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def addWordsSetupInstructions : Program :=
  [.literal 14 1, .literal 9 0, .literal 10 0, .literal 11 0, .copy 21 8]
def addWordsMachinePrefix : Program :=
  addWordsSetupInstructions ++ relocateProgram 5 appendGatePrefix ++ relocateProgram 12 rippleMachinePrefix

theorem addWordsMachinePrefix_length : addWordsMachinePrefix.length = 207 := by
  simp [addWordsMachinePrefix, addWordsSetupInstructions, relocateProgram, appendGatePrefix,
    rippleMachinePrefix_length]

def addWordsSetupResult (s : MachineState) : MachineState :=
  { ((((s.write 14 1).write 9 0).write 10 0).write 11 0).write 21 (s.memory 8) with
    pc := 5, elapsed := s.elapsed+59+wordLength (s.memory 8) }

theorem machineSteps_addWords_setup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (addWordsSetupInstructions++tail) oracle 5 s = some (addWordsSetupResult s) := by
  simp [addWordsSetupInstructions, addWordsSetupResult, machineSteps, machineStep,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

def addWordsCarryScratch : List ℕ := [8,9,10,11,12,14,21]

theorem not_mem_addWordsCarryScratch (i : ℕ) (h : i ∉ rippleLoopScratch) : i ∉ addWordsCarryScratch := by
  simp only [rippleLoopScratch, rippleScratch, addWordsCarryScratch, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at h ⊢
  tauto

/-- Twelve actual instructions create the false gate and retain its real wire as carry. -/
theorem machineSteps_addWords_carry (tail : Program) (oracle : Oracle) (s : MachineState) (cap : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hG : 32 ≤ s.memory 12) (hGC : s.memory 12+3 ≤ cap) (hn : s.memory 8+1 ≤ cap) :
    ∃ result, machineSteps (addWordsMachinePrefix++tail) oracle 12 s = some result ∧
      result.pc = 12 ∧ result.halted = false ∧ result.memory 8 = s.memory 8+1 ∧
      result.memory 12 = s.memory 12+3 ∧ result.memory 21 = s.memory 8 ∧
      result.input = s.input ∧ result.answer = s.answer ∧ result.outputRev = s.outputRev ∧
      result.queryRev = s.queryRev ∧ result.queriesRev = s.queriesRev ∧
      (∀ i, i ∉ addWordsCarryScratch → result.memory i = storeWordsMemory s.memory (s.memory 12) [0,0,0] i) ∧
      result.elapsed ≤ s.elapsed+300*wordLength cap := by
  let setup := addWordsSetupResult s
  let frame := {setup with pc := 0}
  let record : GateRecord := ⟨0,0,0⟩
  let body := appendGateResult frame (s.memory 8) (s.memory 12) record
  have hsetup := machineSteps_addWords_setup (relocateProgram 5 appendGatePrefix ++
    relocateProgram 12 rippleMachinePrefix ++ tail) oracle s hpc hh
  have ha := machineSteps_appendGate_from_state [] oracle frame rfl hh rfl
    (show 32 ≤ frame.memory 12 from hG)
  simp only [List.append_nil] at ha
  change machineSteps appendGatePrefix oracle 7 frame = some body at ha
  obtain ⟨elapsed, hr, ht⟩ := machineSteps_relocate addWordsSetupInstructions appendGatePrefix
    (relocateProgram 12 rippleMachinePrefix++tail) 5 rfl oracle 7 frame body ha frame.elapsed
  have entry : frame.relocate 5 frame.elapsed = setup := rfl
  rw [entry] at hr
  have hprogram : addWordsSetupInstructions ++ relocateProgram 5 appendGatePrefix ++
      (relocateProgram 12 rippleMachinePrefix++tail) = addWordsMachinePrefix++tail := by
    simp only [addWordsMachinePrefix, List.append_assoc]
  rw [hprogram] at hr
  have hs : machineSteps (addWordsMachinePrefix++tail) oracle 5 s = some setup := by
    simpa only [addWordsMachinePrefix, List.append_assoc] using hsetup
  rcases appendGateResult_frame frame (s.memory 8) (s.memory 12) hG record with
    ⟨bpc,bh,b8,b12,b14,bi,ba,bo,bq,bhist,bt⟩
  have bm (i : ℕ) (hi : i ∉ addWordsCarryScratch) :
      body.memory i = storeWordsMemory s.memory (s.memory 12) [0,0,0] i := by
    simp only [addWordsCarryScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    rcases hi with ⟨h8,h9,h10,h11,h12,h14,h21⟩
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [frame, setup, addWordsSetupResult, MachineState.write, h9,h10,h11,h14,h21]
  have b21 : body.memory 21 = s.memory 8 := by
    rw [appendGateResult_memory _ _ _ _ 21 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
    rfl
  refine ⟨body.relocate 5 elapsed, ?_, ?_, bh, b8, b12, b21, bi, ba, bo, bq, bhist, bm, ?_⟩
  · change machineSteps (addWordsMachinePrefix++tail) oracle (5+7) s = _
    rw [machineSteps_add, hs, Option.bind_some]
    exact hr
  · change 5+body.pc=12
    change body.pc=7 at bpc
    omega
  · have hc := appendGateCost_le (s.memory 8) (s.memory 12) record cap
      (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have hw := wordLength_mono (show s.memory 8 ≤ cap by omega)
    have hp := wordLength_pos cap
    change elapsed+frame.elapsed ≤ frame.elapsed+body.elapsed+7*(3*wordLength 5) at ht
    change body.elapsed = frame.elapsed+appendGateCost (s.memory 8) (s.memory 12) record at bt
    have fe : frame.elapsed = s.elapsed+59+wordLength (s.memory 8) := rfl
    change elapsed ≤ _
    norm_num [wordLength] at ht
    omega

end Autoformalization.ReLUQuadrature
