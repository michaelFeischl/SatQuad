module

public import Autoformalization.ReLUQuadrature.MachineAppendGate
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Literal control instructions for the forward pairwise bitwise-AND gate generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def andMachineHeader : Program :=
  [.literal 14 1, .literal 9 2, .branchZero 6 18, .load 10 4, .load 11 7, .store 5 8]
def andMachineFooter : Program := [.add 4 4 14, .add 7 7 14, .add 5 5 14, .sub 6 6 14, .jump 2]
def andMachinePrefix : Program :=
  andMachineHeader ++ relocateProgram 6 appendGatePrefix ++ andMachineFooter

theorem andMachinePrefix_length : andMachinePrefix.length = 18 := by decide

def andInitResult (s : MachineState) : MachineState :=
  { (s.write 14 1).write 9 2 with pc := 2, elapsed := s.elapsed+21 }

theorem machineSteps_and_init (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (andMachinePrefix++tail) oracle 2 s = some (andInitResult s) := by
  simp [andMachinePrefix, andMachineHeader, andInitResult, machineSteps, machineStep,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]

theorem machineSteps_and_zero (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 2) (hh : s.halted = false) (hz : s.memory 6 = 0) :
    machineSteps (andMachinePrefix++tail) oracle 1 s =
      some {s with pc := 18, elapsed := s.elapsed+15} := by
  simp [andMachinePrefix, andMachineHeader, machineSteps, machineStep,
    hpc, hh, hz, instructionCost, Instruction.immediates, wordLength]

def andPrepareCost (s : MachineState) : ℕ :=
  55+wordLength (s.memory 6)+wordLength (s.memory 4)+wordLength (s.memory (s.memory 4))+
    wordLength (s.memory 7)+wordLength (s.memory (s.memory 7))+wordLength (s.memory 5)+wordLength (s.memory 8)
def andPrepareResult (s : MachineState) : MachineState :=
  { ((s.write 10 (s.memory (s.memory 4))).write 11 (s.memory (s.memory 7))).write (s.memory 5) (s.memory 8) with
    pc := 6, elapsed := s.elapsed+andPrepareCost s }

theorem machineSteps_and_prepare (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 2) (hh : s.halted = false) (hz : s.memory 6 ≠ 0)
    (hR : 32 ≤ s.memory 7) :
    machineSteps (andMachinePrefix++tail) oracle 4 s = some (andPrepareResult s) := by
  simp [andMachinePrefix, andMachineHeader, andPrepareResult, andPrepareCost,
    machineSteps, machineStep, hpc, hh, hz, MachineState.write, show s.memory 7 ≠ 10 by omega,
    instructionCost, Instruction.immediates, wordLength]
  omega

def andFooterCost (s : MachineState) : ℕ :=
  101+wordLength (s.memory 4)+wordLength (s.memory 7)+wordLength (s.memory 5)+wordLength (s.memory 6)
def andFooterResult (s : MachineState) : MachineState :=
  { (((s.write 4 (s.memory 4+1)).write 7 (s.memory 7+1)).write 5 (s.memory 5+1)).write 6 (s.memory 6-1) with
    pc := 2, elapsed := s.elapsed+andFooterCost s }

theorem machineSteps_and_footer (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 13) (hh : s.halted = false) (hone : s.memory 14 = 1) :
    machineSteps (andMachinePrefix++tail) oracle 5 s = some (andFooterResult s) := by
  simp [andMachinePrefix, andMachineHeader, andMachineFooter, appendGatePrefix,
    relocateProgram, Instruction.relocate, andFooterResult, andFooterCost,
    machineSteps, machineStep, hpc, hh, hone, MachineState.write,
    instructionCost, Instruction.immediates, wordLength]
  omega

theorem andPrepareCost_le (s : MachineState) (cap : ℕ)
    (hc : s.memory 6 ≤ cap) (hl : s.memory 4 ≤ cap)
    (hv : s.memory (s.memory 4) ≤ cap) (hr : s.memory 7 ≤ cap)
    (hvr : s.memory (s.memory 7) ≤ cap) (ho : s.memory 5 ≤ cap) (hw : s.memory 8 ≤ cap) :
    andPrepareCost s ≤ 62*wordLength cap := by
  have h1 := wordLength_mono hc
  have h2 := wordLength_mono hl
  have h3 := wordLength_mono hv
  have h4 := wordLength_mono ho
  have h5 := wordLength_mono hw
  have h6 := wordLength_mono hr
  have h7 := wordLength_mono hvr
  have hp := wordLength_pos cap
  unfold andPrepareCost
  omega

theorem andFooterCost_le (s : MachineState) (cap : ℕ)
    (hl : s.memory 4 ≤ cap) (hr : s.memory 7 ≤ cap) (ho : s.memory 5 ≤ cap) (hc : s.memory 6 ≤ cap) :
    andFooterCost s ≤ 105*wordLength cap := by
  have h1 := wordLength_mono hl
  have h2 := wordLength_mono ho
  have h3 := wordLength_mono hc
  have h4 := wordLength_mono hr
  have hp := wordLength_pos cap
  unfold andFooterCost
  omega

def andScratch : List ℕ := [4,5,6,7,8,9,10,11,12,14]

theorem not_mem_andScratch (i : ℕ) (hi : 32 ≤ i) : i ∉ andScratch := by
  simp only [andScratch, List.mem_cons, List.not_mem_nil, or_false, not_or]
  omega

structure AndIterationPost (before after : MachineState) : Prop where
  pc_eq : after.pc = 2
  halted_eq : after.halted = false
  input_pointer_eq : after.memory 4 = before.memory 4+1
  right_pointer_eq : after.memory 7 = before.memory 7+1
  output_pointer_eq : after.memory 5 = before.memory 5+1
  count_eq : after.memory 6 = before.memory 6-1
  wire_eq : after.memory 8 = before.memory 8+1
  pointer_eq : after.memory 12 = before.memory 12+3
  one_eq : after.memory 14 = 1
  tag_eq : after.memory 9 = 2
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ∉ andScratch → after.memory i =
    storeWordsMemory (fun a => if a = before.memory 5 then before.memory 8 else before.memory a)
      (before.memory 12) [2,before.memory (before.memory 4),before.memory (before.memory 7)] i

/-- The real preparation and append leave all other low controls unchanged. -/
theorem andAppendResult_control (s : MachineState) (hO : 32 ≤ s.memory 5)
    (hG : 32 ≤ s.memory 12) (i : ℕ) (hi : i < 32)
    (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11)
    (h12 : i ≠ 12) (h14 : i ≠ 14) :
    (appendGateResult {andPrepareResult s with pc := 0} (s.memory 8) (s.memory 12)
      ⟨2,s.memory (s.memory 4),s.memory (s.memory 7)⟩).memory i = s.memory i := by
  rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14,
    storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  simp [andPrepareResult, MachineState.write, h10, h11, show i ≠ s.memory 5 by omega]

/-- All observable fields of the actual one-gate append and footer. -/
theorem andFooterResult_post (s : MachineState) (elapsed : ℕ)
    (hO : 32 ≤ s.memory 5) (hG : 32 ≤ s.memory 12) :
    AndIterationPost s (andFooterResult
      ((appendGateResult {andPrepareResult s with pc := 0} (s.memory 8) (s.memory 12)
        ⟨2,s.memory (s.memory 4),s.memory (s.memory 7)⟩).relocate 6 elapsed)) := by
  let body := appendGateResult {andPrepareResult s with pc := 0} (s.memory 8) (s.memory 12)
    ⟨2,s.memory (s.memory 4),s.memory (s.memory 7)⟩
  have hf := appendGateResult_frame {andPrepareResult s with pc := 0}
    (s.memory 8) (s.memory 12) hG ⟨2,s.memory (s.memory 4),s.memory (s.memory 7)⟩
  have h4 : body.memory 4 = s.memory 4 := andAppendResult_control s hO hG 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : body.memory 5 = s.memory 5 := andAppendResult_control s hO hG 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : body.memory 6 = s.memory 6 := andAppendResult_control s hO hG 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : body.memory 7 = s.memory 7 := andAppendResult_control s hO hG 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htag : body.memory 9 = 2 := by
    simp [body, appendGateResult, appendGateInput, MachineState.write,
      show (9 : ℕ) ≠ s.memory 12 by omega, show (9 : ℕ) ≠ s.memory 12+1 by omega,
      show (9 : ℕ) ≠ s.memory 12+2 by omega]
  change AndIterationPost s (andFooterResult (body.relocate 6 elapsed))
  refine ⟨rfl, hf.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simpa [andFooterResult, MachineState.relocate, MachineState.write] using h4
  · simpa [andFooterResult, MachineState.relocate, MachineState.write] using h7
  · simpa [andFooterResult, MachineState.relocate, MachineState.write] using h5
  · simpa [andFooterResult, MachineState.relocate, MachineState.write] using congrArg (·-1) h6
  · exact hf.2.2.1
  · exact hf.2.2.2.1
  · exact hf.2.2.2.2.1
  · exact htag
  · intro i hi
    simp only [andScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    rcases hi with ⟨h4',h5',h6',h7',h8,h9,h10,h11,h12,h14⟩
    simp only [andFooterResult, MachineState.relocate, MachineState.write, h4', h5', h6', h7', ↓reduceIte]
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [andPrepareResult, MachineState.write, h10, h11]

/-- One real forward iteration, including the relocated seven-instruction gate append. -/
theorem machineSteps_and_iteration (tail : Program) (oracle : Oracle) (s : MachineState) (cap : ℕ)
    (hpc : s.pc = 2) (hh : s.halted = false) (hone : s.memory 14 = 1)
    (htag : s.memory 9 = 2)
    (hc : 0 < s.memory 6) (hcount : s.memory 6 ≤ cap)
    (hL : s.memory 4 ≤ cap) (hR : 32 ≤ s.memory 7) (hRC : s.memory 7 ≤ cap) (hO : 32 ≤ s.memory 5) (hOC : s.memory 5 ≤ cap)
    (hG : 32 ≤ s.memory 12) (hGC : s.memory 12+3 ≤ cap)
    (hW : s.memory 8+1 ≤ cap) (hV : s.memory (s.memory 4) ≤ cap)
    (hVR : s.memory (s.memory 7) ≤ cap) :
    ∃ result, machineSteps (andMachinePrefix++tail) oracle 16 s = some result ∧
      AndIterationPost s result ∧ result.elapsed ≤ s.elapsed+500*wordLength cap := by
  let prepared := andPrepareResult s
  let frame := {prepared with pc := 0}
  have hsmall (i : ℕ) (hi : i < 32) : i ≠ s.memory 5 := by omega
  have p8 : frame.memory 8 = s.memory 8 := by simp [frame, prepared, andPrepareResult, MachineState.write, hsmall 8 (by decide)]
  have p12 : frame.memory 12 = s.memory 12 := by simp [frame, prepared, andPrepareResult, MachineState.write, hsmall 12 (by decide)]
  have p14 : frame.memory 14 = 1 := by simp [frame, prepared, andPrepareResult, MachineState.write, hsmall 14 (by decide), hone]
  have p9 : frame.memory 9 = 2 := by simp [frame, prepared, andPrepareResult, MachineState.write, hsmall 9 (by decide), htag]
  have p10 : frame.memory 10 = s.memory (s.memory 4) := by simp [frame, prepared, andPrepareResult, MachineState.write, hsmall 10 (by decide)]
  have p11 : frame.memory 11 = s.memory (s.memory 7) := by simp [frame, prepared, andPrepareResult, MachineState.write, hsmall 11 (by decide)]
  let record : GateRecord := ⟨2,s.memory (s.memory 4),s.memory (s.memory 7)⟩
  let body := appendGateResult frame (s.memory 8) (s.memory 12) record
  have ha := machineSteps_appendGate_from_state [] oracle frame rfl hh p14 (by rw [p12]; exact hG)
  simp only [List.append_nil, p8, p12, p9, p10, p11] at ha
  obtain ⟨elapsed, hr, ht⟩ := machineSteps_relocate andMachineHeader appendGatePrefix
    (andMachineFooter++tail) 6 rfl oracle 7 frame body ha frame.elapsed
  have entry : frame.relocate 6 frame.elapsed = prepared := rfl
  rw [entry] at hr
  have hprogram : andMachineHeader ++ relocateProgram 6 appendGatePrefix ++ (andMachineFooter++tail) =
      andMachinePrefix++tail := by simp only [andMachinePrefix, List.append_assoc]
  rw [hprogram] at hr
  rcases appendGateResult_frame frame (s.memory 8) (s.memory 12) hG record with
    ⟨bpc, bh, b8, b12, b14, bi, ba, bo, bq, bhist, bt⟩
  change body.pc = 7 at bpc
  have hf := machineSteps_and_footer tail oracle (body.relocate 6 elapsed)
    (by change 6+body.pc=13; omega) bh b14
  have hp := machineSteps_and_prepare tail oracle s hpc hh (by omega) hR
  refine ⟨andFooterResult (body.relocate 6 elapsed), ?_, andFooterResult_post s elapsed hO hG, ?_⟩
  · change machineSteps (andMachinePrefix++tail) oracle (4+(7+5)) s = _
    rw [machineSteps_add, hp, Option.bind_some, machineSteps_add, hr, Option.bind_some]
    exact hf
  · have c7 : body.memory 7 = s.memory 7 := andAppendResult_control s hO hG 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c4 : body.memory 4 = s.memory 4 := andAppendResult_control s hO hG 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c5 : body.memory 5 = s.memory 5 := andAppendResult_control s hO hG 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have c6 : body.memory 6 = s.memory 6 := andAppendResult_control s hO hG 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hpCost := andPrepareCost_le s cap hcount hL hV hRC hVR hOC (by omega)
    have haCost := appendGateCost_le (s.memory 8) (s.memory 12) record cap
      (by omega) (by omega) (by dsimp [record]; omega) hV hVR
    have hfCost := andFooterCost_le (body.relocate 6 elapsed) cap
      (by change body.memory 4 ≤ cap; rw [c4]; exact hL)
      (by change body.memory 7 ≤ cap; rw [c7]; exact hRC)
      (by change body.memory 5 ≤ cap; rw [c5]; exact hOC)
      (by change body.memory 6 ≤ cap; rw [c6]; exact hcount)
    have hw := wordLength_pos cap
    change elapsed+frame.elapsed ≤ frame.elapsed+body.elapsed+7*(3*wordLength 6) at ht
    change body.elapsed = frame.elapsed+appendGateCost (s.memory 8) (s.memory 12) record at bt
    have fe : frame.elapsed = s.elapsed+andPrepareCost s := rfl
    change elapsed+andFooterCost (body.relocate 6 elapsed) ≤ _
    norm_num [wordLength] at ht
    omega

end Autoformalization.ReLUQuadrature
