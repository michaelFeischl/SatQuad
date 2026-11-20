module

public import Autoformalization.ReLUQuadrature.MachineTemplateChain
public import Autoformalization.ReLUQuadrature.ArithmeticGates

/-! A closed actual machine program generating the fixed full-adder template in RAM. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def fullAdderTemplateHeader : Program := [.copy 27 8, .literal 14 1]

def fullAdderTemplateOutputs : Program :=
  [.literal 28 13, .add 28 28 27, .literal 29 15, .add 29 29 27]

/-- No runtime network, word width or global wire index occurs in this instruction list. -/
def fullAdderTemplatePrefix : Program :=
  fullAdderTemplateHeader ++ relocateProgram 2 BooleanCircuit.fullAdder.chain.templateProgram ++
    relocateProgram 179 fullAdderTemplateOutputs

def fullAdderHeaderResult (frame : MachineState) : MachineState :=
  { (frame.write 27 (frame.memory 8)).write 14 1 with
    pc := 2
    elapsed := frame.elapsed + 23 + wordLength (frame.memory 8) }

def fullAdderOutputsResult (frame : MachineState) : MachineState :=
  { (frame.write 28 (frame.memory 27 + 13)).write 29 (frame.memory 27 + 15) with
    pc := 4
    elapsed := frame.elapsed + 84 + 2 * wordLength (frame.memory 27) }

theorem fullAdder_templateProgram_length :
    BooleanCircuit.fullAdder.chain.templateProgram.length = 177 := by
  simp [BooleanCircuit.fullAdder, GateChain.templateProgram, templateGatePrefix, templateGateSetup,
    wireReferenceSteps, appendGatePrefix]

theorem fullAdderTemplatePrefix_length : fullAdderTemplatePrefix.length = 183 := by
  simp [fullAdderTemplatePrefix, fullAdderTemplateHeader, fullAdderTemplateOutputs,
    fullAdder_templateProgram_length]

theorem machineSteps_fullAdderHeader (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hpc : frame.pc = 0) (hrun : frame.halted = false) :
    machineSteps (fullAdderTemplateHeader ++ tail) oracle 2 frame = some (fullAdderHeaderResult frame) := by
  simp [fullAdderTemplateHeader, fullAdderHeaderResult, machineSteps, machineStep,
    MachineState.write, instructionCost, Instruction.immediates, hpc, hrun, wordLength]
  omega

theorem machineSteps_fullAdderOutputs (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hpc : frame.pc = 0) (hrun : frame.halted = false) :
    machineSteps (fullAdderTemplateOutputs ++ tail) oracle 4 frame = some (fullAdderOutputsResult frame) := by
  simp [fullAdderTemplateOutputs, fullAdderOutputsResult, machineSteps, machineStep,
    MachineState.write, instructionCost, Instruction.immediates, hpc, hrun, wordLength]
  constructor
  · funext i
    by_cases h28 : i = 28 <;> by_cases h29 : i = 29 <;> simp [h28, h29, Nat.add_comm]
  · omega

/-- Literal new records, with the initial wire counter and caller input-map cells substituted. -/
def fullAdderTemplateWords (frame : MachineState) : List ℕ :=
  (BooleanCircuit.fullAdder.chain.spliceRecords (frame.memory 8)
    (fun i => frame.memory (24 + i.val))).flatMap GateRecord.words

theorem fullAdderHeaderResult_inputMap (frame : MachineState) (i : Fin 3) :
    (fullAdderHeaderResult frame).memory (24 + i.val) = frame.memory (24 + i.val) := by
  have h14 : 24 + i.val ≠ 14 := by omega
  have h27 : 24 + i.val ≠ 27 := by omega
  simp [fullAdderHeaderResult, MachineState.write, h14, h27]

theorem fullAdderHeaderResult_words (frame : MachineState) :
    BooleanCircuit.fullAdder.chain.templateWords (fullAdderHeaderResult frame) = fullAdderTemplateWords frame := by
  unfold GateChain.templateWords fullAdderTemplateWords
  simp only [fullAdderHeaderResult_inputMap]
  rfl

theorem fullAdderTemplateWords_length (frame : MachineState) :
    (fullAdderTemplateWords frame).length = 48 := by
  rw [← fullAdderHeaderResult_words, GateChain.templateWords_length]
  rfl

/-- The observable outcome of the closed program, including every non-scratch RAM cell. -/
structure FullAdderTemplatePost (before after : MachineState) : Prop where
  pc_eq : after.pc = 183
  halted_eq : after.halted = false
  wire_eq : after.memory 8 = before.memory 8 + 16
  pointer_eq : after.memory 12 = before.memory 12 + 48
  one_eq : after.memory 14 = 1
  base_eq : after.memory 27 = before.memory 8
  sum_eq : after.memory 28 = before.memory 8 + 13
  carry_eq : after.memory 29 = before.memory 8 + 15
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 12 → i ≠ 14 →
    i ≠ 27 → i ≠ 28 → i ≠ 29 →
    after.memory i = storeWordsMemory before.memory (before.memory 12) (fullAdderTemplateWords before) i

/-- The four output instructions retain the actual generated RAM and expose both source output wires. -/
theorem fullAdderOutputsResult_post (frame middle : MachineState) (elapsed : ℕ)
    (hheap : 32 ≤ frame.memory 12)
    (h : TemplatePost (fullAdderHeaderResult frame) middle (fullAdderTemplateWords frame) 16 177) :
    FullAdderTemplatePost frame
      ((fullAdderOutputsResult { middle with pc := 0, elapsed := 0 }).relocate 179 elapsed) := by
  have hb : middle.memory 27 = frame.memory 8 := by
    have hm := h.memory_below 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (show 27 < (fullAdderHeaderResult frame).memory 12 by
        simpa [fullAdderHeaderResult, MachineState.write] using (show 27 < frame.memory 12 by omega))
    simpa [fullAdderHeaderResult, MachineState.write] using hm
  have hw : middle.memory 8 = frame.memory 8 + 16 := by
    simpa [fullAdderHeaderResult, MachineState.write] using h.wire_eq
  have hp : middle.memory 12 = frame.memory 12 + 48 := by
    simpa [fullAdderHeaderResult, MachineState.write, fullAdderTemplateWords_length] using h.pointer_eq
  refine ⟨rfl, h.halted_eq, ?_, ?_, ?_, ?_, ?_, ?_, h.input_eq, h.answer_eq,
    h.output_eq, h.query_eq, h.history_eq, ?_⟩
  · simpa [fullAdderOutputsResult, MachineState.relocate, MachineState.write] using hw
  · simpa [fullAdderOutputsResult, MachineState.relocate, MachineState.write] using hp
  · simpa [fullAdderOutputsResult, MachineState.relocate, MachineState.write] using h.one_eq
  · simpa [fullAdderOutputsResult, MachineState.relocate, MachineState.write] using hb
  · simp [fullAdderOutputsResult, MachineState.relocate, MachineState.write, hb]
  · simp [fullAdderOutputsResult, MachineState.relocate, MachineState.write, hb]
  · intro i h8 h9 h10 h11 h12 h14 h27 h28 h29
    simp only [fullAdderOutputsResult, MachineState.relocate, MachineState.write, h29, h28, ↓reduceIte]
    rw [h.memory_eq i h8 h9 h10 h11 h12 h14]
    change storeWordsMemory (fullAdderHeaderResult frame).memory (frame.memory 12)
      (fullAdderTemplateWords frame) i = _
    apply storeWordsMemory_congr_at
    simp [fullAdderHeaderResult, MachineState.write, h27, h14]

/-- Execute the closed template with actual memory operands, arbitrary untouched suffix and explicit internal caps. -/
theorem machineSteps_fullAdderTemplate (tail : Program) (oracle : Oracle) (frame : MachineState) (cap : ℕ)
    (hpc : frame.pc = 0) (hrun : frame.halted = false)
    (hheap : 32 ≤ frame.memory 12) (hheapCap : frame.memory 12 + 48 ≤ cap)
    (hwireCap : frame.memory 8 + 16 ≤ cap)
    (hinputs : ∀ i : Fin 3, frame.memory (24 + i.val) ≤ cap) :
    ∃ result, machineSteps (fullAdderTemplatePrefix ++ tail) oracle 183 frame = some result ∧
      FullAdderTemplatePost frame result ∧ result.elapsed ≤ frame.elapsed + 13000 * wordLength cap := by
  let header := fullAdderHeaderResult frame
  let localFrame := { header with pc := 0, elapsed := 0 }
  have hlHeap : 32 ≤ localFrame.memory 12 := by simpa [localFrame, header, fullAdderHeaderResult, MachineState.write] using hheap
  have hlHeapCap : localFrame.memory 12 + 3 * BooleanCircuit.fullAdder.chain.gateCount ≤ cap := by
    simpa [localFrame, header, fullAdderHeaderResult, MachineState.write, BooleanCircuit.fullAdder, GateChain.gateCount] using hheapCap
  have hlGlobal : localFrame.memory 27 + (19 - 3) ≤ cap := by
    simpa [localFrame, header, fullAdderHeaderResult, MachineState.write] using hwireCap
  have hlInputs : ∀ i : Fin 3, localFrame.memory (24 + i.val) ≤ cap := by
    intro i
    change (fullAdderHeaderResult frame).memory (24 + i.val) ≤ cap
    rw [fullAdderHeaderResult_inputMap]
    exact hinputs i
  obtain ⟨middle, hmRun, hmPost, hmCost⟩ := machineSteps_templateChain [] oracle
    BooleanCircuit.fullAdder.chain localFrame cap 177 rfl hrun rfl hlHeap rfl hlHeapCap
    (by change 24 + 19 ≤ cap; omega) hlGlobal hlInputs (by rw [fullAdder_templateProgram_length])
  simp only [List.append_nil] at hmRun
  have hpost : TemplatePost header middle (fullAdderTemplateWords frame) 16 177 := by
    have hp := hmPost.reset_source 0 0
    change TemplatePost header middle (BooleanCircuit.fullAdder.chain.templateWords header) 16
      BooleanCircuit.fullAdder.chain.templateProgram.length at hp
    simpa only [header, fullAdderHeaderResult_words, fullAdder_templateProgram_length] using hp
  have hcLocal : middle.elapsed ≤ 11008 * wordLength cap := by
    change middle.elapsed ≤ 0 + (400 + 36 * wordLength 177) * wordLength cap * 16 at hmCost
    norm_num only [show wordLength 177 = 8 from rfl] at hmCost
    omega
  let pre := fullAdderTemplateHeader ++ relocateProgram 2 BooleanCircuit.fullAdder.chain.templateProgram
  have hpre : pre.length = 179 := by simp [pre, fullAdderTemplateHeader, fullAdder_templateProgram_length]
  obtain ⟨bodyTime, hbody, hbodyCost⟩ := machineSteps_relocate fullAdderTemplateHeader
    BooleanCircuit.fullAdder.chain.templateProgram (relocateProgram 179 fullAdderTemplateOutputs ++ tail)
    2 rfl oracle 177 localFrame middle (by simpa only [fullAdder_templateProgram_length] using hmRun) header.elapsed
  have hentry : localFrame.relocate 2 header.elapsed = header := rfl
  rw [hentry] at hbody
  let body := middle.relocate 2 bodyTime
  have hbodyPC : body.pc = 179 := by simp [body, MachineState.relocate, hpost.pc_eq]
  let footerFrame := { body with pc := 0, elapsed := 0 }
  have hfooter := machineSteps_fullAdderOutputs [] oracle footerFrame rfl hpost.halted_eq
  simp only [List.append_nil] at hfooter
  obtain ⟨finalTime, hfooterRun, hfooterCost⟩ := machineSteps_relocate pre fullAdderTemplateOutputs tail
    179 hpre oracle 4 footerFrame (fullAdderOutputsResult footerFrame) hfooter bodyTime
  have hfooterEntry : footerFrame.relocate 179 bodyTime = body := by
    change { body with pc := 179 + 0, elapsed := bodyTime } = body
    rw [Nat.add_zero, ← hbodyPC]
    rfl
  rw [hfooterEntry] at hfooterRun
  refine ⟨(fullAdderOutputsResult footerFrame).relocate 179 finalTime, ?_, ?_, ?_⟩
  · have hhead := machineSteps_fullAdderHeader
      (relocateProgram 2 BooleanCircuit.fullAdder.chain.templateProgram ++
        relocateProgram 179 fullAdderTemplateOutputs ++ tail) oracle frame hpc hrun
    have hhead' : machineSteps (fullAdderTemplatePrefix ++ tail) oracle 2 frame = some header := by
      simpa only [fullAdderTemplatePrefix, List.append_assoc] using hhead
    have hbody' : machineSteps (fullAdderTemplatePrefix ++ tail) oracle 177 header = some body := by
      simpa only [fullAdderTemplatePrefix, List.append_assoc] using hbody
    have hfooter' : machineSteps (fullAdderTemplatePrefix ++ tail) oracle 4 body =
        some ((fullAdderOutputsResult footerFrame).relocate 179 finalTime) := hfooterRun
    change machineSteps (fullAdderTemplatePrefix ++ tail) oracle (2 + (177 + 4)) frame = _
    rw [machineSteps_add, hhead', Option.bind_some, machineSteps_add, hbody', Option.bind_some]
    exact hfooter'
  · exact fullAdderOutputsResult_post frame middle finalTime hheap hpost
  · have hb : middle.memory 27 = frame.memory 8 := by
      have hh := hpost.template_map hlHeap
      simpa [localFrame, header, fullAdderHeaderResult, MachineState.write] using hh.1
    have hw := wordLength_mono (show frame.memory 8 ≤ cap by omega)
    have hwpos := wordLength_pos cap
    change bodyTime + 0 ≤ header.elapsed + middle.elapsed + 177 * (3 * wordLength 2) at hbodyCost
    change finalTime + 0 ≤ bodyTime + (84 + 2 * wordLength (middle.memory 27)) + 4 * (3 * wordLength 179) at hfooterCost
    rw [hb] at hfooterCost
    norm_num only [show wordLength 2 = 2 from rfl, show wordLength 179 = 8 from rfl] at hbodyCost hfooterCost
    change finalTime ≤ frame.elapsed + 13000 * wordLength cap
    change bodyTime ≤ frame.elapsed + 23 + wordLength (frame.memory 8) + middle.elapsed + 1062 at hbodyCost
    omega

/-- Every one of the 48 generated heap cells contains the corresponding literal template word. -/
theorem FullAdderTemplatePost.heap {frame result : MachineState} (h : FullAdderTemplatePost frame result)
    (hheap : 32 ≤ frame.memory 12) (i : Fin (fullAdderTemplateWords frame).length) :
    result.memory (frame.memory 12 + i.val) = (fullAdderTemplateWords frame)[i.val] := by
  rw [h.memory_eq _ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega), storeWordsMemory_get]

/-- Metadata 20–23 and all three input references 24–26 are retained verbatim. -/
theorem FullAdderTemplatePost.metadata {frame result : MachineState} (h : FullAdderTemplatePost frame result)
    (hheap : 32 ≤ frame.memory 12) (i : ℕ) (hi : 20 ≤ i ∧ i ≤ 26) :
    result.memory i = frame.memory i := by
  rw [h.memory_eq i (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)]
  exact storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))

/-- The generated words are precisely the new suffix of the actual dependent circuit splice. -/
theorem fullAdderTemplateWords_splice {m n : ℕ} (base : GateChain m n) (wiring : Fin 3 → Fin n)
    (frame : MachineState) (hw : frame.memory 8 = n)
    (hi : ∀ i : Fin 3, frame.memory (24 + i.val) = (wiring i).val) :
    base.ramWords ++ fullAdderTemplateWords frame =
      (base.splice BooleanCircuit.fullAdder.chain wiring).1.ramWords := by
  unfold GateChain.ramWords fullAdderTemplateWords
  rw [GateChain.splice_records, List.flatMap_append, hw]
  simp only [hi]

/-- The final registers refer to the source full adder's actual sum and carry outputs after splicing. -/
theorem FullAdderTemplatePost.splice_outputs {m n : ℕ} (base : GateChain m n) (wiring : Fin 3 → Fin n)
    {frame result : MachineState} (h : FullAdderTemplatePost frame result) (hw : frame.memory 8 = n) :
    result.memory 28 = ((base.splice BooleanCircuit.fullAdder.chain wiring).2
      (BooleanCircuit.fullAdder.outputs 0)).val ∧
    result.memory 29 = ((base.splice BooleanCircuit.fullAdder.chain wiring).2
      (BooleanCircuit.fullAdder.outputs 1)).val := by
  rw [h.sum_eq, h.carry_eq, hw, GateChain.splice_wire_val, GateChain.splice_wire_val]
  simp [BooleanCircuit.fullAdder, spliceWireIndex]

/-- Source-typed instantiation discharges the input-reference caps and consumes the actual splice identities. -/
theorem machineSteps_fullAdderTemplate_splice (tail : Program) (oracle : Oracle)
    {m n : ℕ} (base : GateChain m n) (wiring : Fin 3 → Fin n) (frame : MachineState) (cap : ℕ)
    (hpc : frame.pc = 0) (hrun : frame.halted = false)
    (hw : frame.memory 8 = n) (hi : ∀ i : Fin 3, frame.memory (24 + i.val) = (wiring i).val)
    (hheap : 32 ≤ frame.memory 12) (hheapCap : frame.memory 12 + 48 ≤ cap) (hn : n + 16 ≤ cap) :
    ∃ result, machineSteps (fullAdderTemplatePrefix ++ tail) oracle 183 frame = some result ∧
      FullAdderTemplatePost frame result ∧ result.elapsed ≤ frame.elapsed + 13000 * wordLength cap ∧
      base.ramWords ++ fullAdderTemplateWords frame = (base.splice BooleanCircuit.fullAdder.chain wiring).1.ramWords ∧
      result.memory 28 = ((base.splice BooleanCircuit.fullAdder.chain wiring).2 (BooleanCircuit.fullAdder.outputs 0)).val ∧
      result.memory 29 = ((base.splice BooleanCircuit.fullAdder.chain wiring).2 (BooleanCircuit.fullAdder.outputs 1)).val := by
  have hinputs : ∀ i : Fin 3, frame.memory (24 + i.val) ≤ cap := by
    intro i
    rw [hi i]
    have hlt := (wiring i).isLt
    omega
  obtain ⟨result, he, hp, hc⟩ := machineSteps_fullAdderTemplate tail oracle frame cap hpc hrun
    hheap hheapCap (by simpa only [hw] using hn) hinputs
  exact ⟨result, he, hp, hc, fullAdderTemplateWords_splice base wiring frame hw hi,
    hp.splice_outputs base wiring hw⟩

end Autoformalization.ReLUQuadrature
