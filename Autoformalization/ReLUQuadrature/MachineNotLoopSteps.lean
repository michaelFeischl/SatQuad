module

public import Autoformalization.ReLUQuadrature.MachineAppendGate
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Literal control instructions for the forward bitwise-NOT gate generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def notMachineHeader : Program :=
  [.literal 14 1, .literal 9 1, .literal 11 0, .branchZero 6 17, .load 10 4, .store 5 8]
def notMachineFooter : Program := [.add 4 4 14, .add 5 5 14, .sub 6 6 14, .jump 3]
def notMachinePrefix : Program :=
  notMachineHeader ++ relocateProgram 6 appendGatePrefix ++ notMachineFooter

theorem notMachinePrefix_length : notMachinePrefix.length = 17 := by decide

def notInitResult (s : MachineState) : MachineState :=
  { ((s.write 14 1).write 9 1).write 11 0 with pc := 3, elapsed := s.elapsed+30 }

theorem machineSteps_not_init (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (notMachinePrefix++tail) oracle 3 s = some (notInitResult s) := by
  simp [notMachinePrefix, notMachineHeader, notInitResult, machineSteps, machineStep,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]

theorem machineSteps_not_zero (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 3) (hh : s.halted = false) (hz : s.memory 6 = 0) :
    machineSteps (notMachinePrefix++tail) oracle 1 s =
      some {s with pc := 17, elapsed := s.elapsed+16} := by
  simp [notMachinePrefix, notMachineHeader, machineSteps, machineStep,
    hpc, hh, hz, instructionCost, Instruction.immediates, wordLength]

def notPrepareCost (s : MachineState) : ℕ :=
  43+wordLength (s.memory 6)+wordLength (s.memory 4)+wordLength (s.memory (s.memory 4))+
    wordLength (s.memory 5)+wordLength (s.memory 8)
def notPrepareResult (s : MachineState) : MachineState :=
  { (s.write 10 (s.memory (s.memory 4))).write (s.memory 5) (s.memory 8) with
    pc := 6, elapsed := s.elapsed+notPrepareCost s }

theorem machineSteps_not_prepare (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 3) (hh : s.halted = false) (hz : s.memory 6 ≠ 0) :
    machineSteps (notMachinePrefix++tail) oracle 3 s = some (notPrepareResult s) := by
  simp [notMachinePrefix, notMachineHeader, notPrepareResult, notPrepareCost,
    machineSteps, machineStep, hpc, hh, hz, MachineState.write,
    instructionCost, Instruction.immediates, wordLength]
  omega

def notFooterCost (s : MachineState) : ℕ :=
  78+wordLength (s.memory 4)+wordLength (s.memory 5)+wordLength (s.memory 6)
def notFooterResult (s : MachineState) : MachineState :=
  { ((s.write 4 (s.memory 4+1)).write 5 (s.memory 5+1)).write 6 (s.memory 6-1) with
    pc := 3, elapsed := s.elapsed+notFooterCost s }

theorem machineSteps_not_footer (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 13) (hh : s.halted = false) (hone : s.memory 14 = 1) :
    machineSteps (notMachinePrefix++tail) oracle 4 s = some (notFooterResult s) := by
  simp [notMachinePrefix, notMachineHeader, notMachineFooter, appendGatePrefix,
    relocateProgram, Instruction.relocate, notFooterResult, notFooterCost,
    machineSteps, machineStep, hpc, hh, hone, MachineState.write,
    instructionCost, Instruction.immediates, wordLength]
  omega

theorem notPrepareCost_le (s : MachineState) (cap : ℕ)
    (hc : s.memory 6 ≤ cap) (hl : s.memory 4 ≤ cap)
    (hv : s.memory (s.memory 4) ≤ cap) (ho : s.memory 5 ≤ cap) (hw : s.memory 8 ≤ cap) :
    notPrepareCost s ≤ 48*wordLength cap := by
  have h1 := wordLength_mono hc
  have h2 := wordLength_mono hl
  have h3 := wordLength_mono hv
  have h4 := wordLength_mono ho
  have h5 := wordLength_mono hw
  have hp := wordLength_pos cap
  unfold notPrepareCost
  omega

theorem notFooterCost_le (s : MachineState) (cap : ℕ)
    (hl : s.memory 4 ≤ cap) (ho : s.memory 5 ≤ cap) (hc : s.memory 6 ≤ cap) :
    notFooterCost s ≤ 81*wordLength cap := by
  have h1 := wordLength_mono hl
  have h2 := wordLength_mono ho
  have h3 := wordLength_mono hc
  have hp := wordLength_pos cap
  unfold notFooterCost
  omega

def notScratch : List ℕ := [4,5,6,8,9,10,11,12,14]

theorem not_mem_notScratch (i : ℕ) (hi : 32 ≤ i) : i ∉ notScratch := by
  simp only [notScratch, List.mem_cons, List.not_mem_nil, or_false, not_or]
  omega

structure NotIterationPost (before after : MachineState) : Prop where
  pc_eq : after.pc = 3
  halted_eq : after.halted = false
  input_pointer_eq : after.memory 4 = before.memory 4+1
  output_pointer_eq : after.memory 5 = before.memory 5+1
  count_eq : after.memory 6 = before.memory 6-1
  wire_eq : after.memory 8 = before.memory 8+1
  pointer_eq : after.memory 12 = before.memory 12+3
  one_eq : after.memory 14 = 1
  tag_eq : after.memory 9 = 1
  zero_eq : after.memory 11 = 0
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ∉ notScratch → after.memory i =
    storeWordsMemory (fun a => if a = before.memory 5 then before.memory 8 else before.memory a)
      (before.memory 12) [1,before.memory (before.memory 4),0] i

/-- The real preparation and append leave all other low controls unchanged. -/
theorem notAppendResult_control (s : MachineState) (hO : 32 ≤ s.memory 5)
    (hG : 32 ≤ s.memory 12) (i : ℕ) (hi : i < 32)
    (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11)
    (h12 : i ≠ 12) (h14 : i ≠ 14) :
    (appendGateResult {notPrepareResult s with pc := 0} (s.memory 8) (s.memory 12)
      ⟨1,s.memory (s.memory 4),0⟩).memory i = s.memory i := by
  rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14,
    storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  simp [notPrepareResult, MachineState.write, h10, show i ≠ s.memory 5 by omega]

/-- All observable fields of the actual one-gate append and footer. -/
theorem notFooterResult_post (s : MachineState) (elapsed : ℕ)
    (hO : 32 ≤ s.memory 5) (hG : 32 ≤ s.memory 12) :
    NotIterationPost s (notFooterResult
      ((appendGateResult {notPrepareResult s with pc := 0} (s.memory 8) (s.memory 12)
        ⟨1,s.memory (s.memory 4),0⟩).relocate 6 elapsed)) := by
  let body := appendGateResult {notPrepareResult s with pc := 0} (s.memory 8) (s.memory 12)
    ⟨1,s.memory (s.memory 4),0⟩
  have hf := appendGateResult_frame {notPrepareResult s with pc := 0}
    (s.memory 8) (s.memory 12) hG ⟨1,s.memory (s.memory 4),0⟩
  have h4 : body.memory 4 = s.memory 4 := notAppendResult_control s hO hG 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : body.memory 5 = s.memory 5 := notAppendResult_control s hO hG 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : body.memory 6 = s.memory 6 := notAppendResult_control s hO hG 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htag : body.memory 9 = 1 := by
    simp [body, appendGateResult, appendGateInput, MachineState.write,
      show (9 : ℕ) ≠ s.memory 12 by omega, show (9 : ℕ) ≠ s.memory 12+1 by omega,
      show (9 : ℕ) ≠ s.memory 12+2 by omega]
  have hzero : body.memory 11 = 0 := by
    simp [body, appendGateResult, appendGateInput, MachineState.write,
      show (11 : ℕ) ≠ s.memory 12 by omega, show (11 : ℕ) ≠ s.memory 12+1 by omega,
      show (11 : ℕ) ≠ s.memory 12+2 by omega]
  change NotIterationPost s (notFooterResult (body.relocate 6 elapsed))
  refine ⟨rfl, hf.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simpa [notFooterResult, MachineState.relocate, MachineState.write] using h4
  · simpa [notFooterResult, MachineState.relocate, MachineState.write] using h5
  · simpa [notFooterResult, MachineState.relocate, MachineState.write] using congrArg (·-1) h6
  · exact hf.2.2.1
  · exact hf.2.2.2.1
  · exact hf.2.2.2.2.1
  · exact htag
  · exact hzero
  · intro i hi
    simp only [notScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    rcases hi with ⟨h4',h5',h6',h8,h9,h10,h11,h12,h14⟩
    simp only [notFooterResult, MachineState.relocate, MachineState.write, h4', h5', h6', ↓reduceIte]
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [notPrepareResult, MachineState.write, h10]

/-- One real forward iteration, including the relocated seven-instruction gate append. -/
theorem machineSteps_not_iteration (tail : Program) (oracle : Oracle) (s : MachineState) (cap : ℕ)
    (hpc : s.pc = 3) (hh : s.halted = false) (hone : s.memory 14 = 1)
    (htag : s.memory 9 = 1) (hzero : s.memory 11 = 0)
    (hc : 0 < s.memory 6) (hcount : s.memory 6 ≤ cap)
    (hL : s.memory 4 ≤ cap) (hO : 32 ≤ s.memory 5) (hOC : s.memory 5 ≤ cap)
    (hG : 32 ≤ s.memory 12) (hGC : s.memory 12+3 ≤ cap)
    (hW : s.memory 8+1 ≤ cap) (hV : s.memory (s.memory 4) ≤ cap) :
    ∃ result, machineSteps (notMachinePrefix++tail) oracle 14 s = some result ∧
      NotIterationPost s result ∧ result.elapsed ≤ s.elapsed+400*wordLength cap := by
  let prepared := notPrepareResult s
  let frame := {prepared with pc := 0}
  have hsmall (i : ℕ) (hi : i < 32) : i ≠ s.memory 5 := by omega
  have p8 : frame.memory 8 = s.memory 8 := by simp [frame, prepared, notPrepareResult, MachineState.write, hsmall 8 (by decide)]
  have p12 : frame.memory 12 = s.memory 12 := by simp [frame, prepared, notPrepareResult, MachineState.write, hsmall 12 (by decide)]
  have p14 : frame.memory 14 = 1 := by simp [frame, prepared, notPrepareResult, MachineState.write, hsmall 14 (by decide), hone]
  have p9 : frame.memory 9 = 1 := by simp [frame, prepared, notPrepareResult, MachineState.write, hsmall 9 (by decide), htag]
  have p10 : frame.memory 10 = s.memory (s.memory 4) := by simp [frame, prepared, notPrepareResult, MachineState.write, hsmall 10 (by decide)]
  have p11 : frame.memory 11 = 0 := by simp [frame, prepared, notPrepareResult, MachineState.write, hsmall 11 (by decide), hzero]
  let record : GateRecord := ⟨1,s.memory (s.memory 4),0⟩
  let body := appendGateResult frame (s.memory 8) (s.memory 12) record
  have ha := machineSteps_appendGate_from_state [] oracle frame rfl hh p14 (by rw [p12]; exact hG)
  simp only [List.append_nil, p8, p12, p9, p10, p11] at ha
  obtain ⟨elapsed, hr, ht⟩ := machineSteps_relocate notMachineHeader appendGatePrefix
    (notMachineFooter++tail) 6 rfl oracle 7 frame body ha frame.elapsed
  have entry : frame.relocate 6 frame.elapsed = prepared := rfl
  rw [entry] at hr
  have hprogram : notMachineHeader ++ relocateProgram 6 appendGatePrefix ++ (notMachineFooter++tail) =
      notMachinePrefix++tail := by simp only [notMachinePrefix, List.append_assoc]
  rw [hprogram] at hr
  rcases appendGateResult_frame frame (s.memory 8) (s.memory 12) hG record with
    ⟨bpc, bh, b8, b12, b14, bi, ba, bo, bq, bhist, bt⟩
  change body.pc = 7 at bpc
  have hf := machineSteps_not_footer tail oracle (body.relocate 6 elapsed)
    (by change 6+body.pc=13; omega) bh b14
  have hp := machineSteps_not_prepare tail oracle s hpc hh (by omega)
  refine ⟨notFooterResult (body.relocate 6 elapsed), ?_, notFooterResult_post s elapsed hO hG, ?_⟩
  · change machineSteps (notMachinePrefix++tail) oracle (3+(7+4)) s = _
    rw [machineSteps_add, hp, Option.bind_some, machineSteps_add, hr, Option.bind_some]
    exact hf
  · have c4 : body.memory 4 = s.memory 4 := notAppendResult_control s hO hG 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c5 : body.memory 5 = s.memory 5 := notAppendResult_control s hO hG 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c6 : body.memory 6 = s.memory 6 := notAppendResult_control s hO hG 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hpCost := notPrepareCost_le s cap hcount hL hV hOC (by omega)
    have haCost := appendGateCost_le (s.memory 8) (s.memory 12) record cap
      (by omega) (by omega) (by dsimp [record]; omega) hV (Nat.zero_le _)
    have hfCost := notFooterCost_le (body.relocate 6 elapsed) cap
      (by change body.memory 4 ≤ cap; rw [c4]; exact hL)
      (by change body.memory 5 ≤ cap; rw [c5]; exact hOC)
      (by change body.memory 6 ≤ cap; rw [c6]; exact hcount)
    have hw := wordLength_pos cap
    change elapsed+frame.elapsed ≤ frame.elapsed+body.elapsed+7*(3*wordLength 6) at ht
    change body.elapsed = frame.elapsed+appendGateCost (s.memory 8) (s.memory 12) record at bt
    have fe : frame.elapsed = s.elapsed+notPrepareCost s := rfl
    change elapsed+notFooterCost (body.relocate 6 elapsed) ≤ _
    norm_num [wordLength] at ht
    omega

end Autoformalization.ReLUQuadrature
