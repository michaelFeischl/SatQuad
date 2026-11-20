module

public import Autoformalization.ReLUQuadrature.MachineAppendGate
public import Autoformalization.ReLUQuadrature.MachineWireReference
public import Autoformalization.ReLUQuadrature.MachineBlockExecution
public import Autoformalization.ReLUQuadrature.MachineProgramExtension

/-! Actual payload preparation and RAM append for one gate of a fixed three-input template. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- This instruction syntax depends only on the fixed template gate, never on caller wire values. -/
def templateGateSetup {l : ℕ} : Gate l → Program
  | .fixed value => [.literal 9 0, .literal 10 value.toNat, .literal 11 0]
  | .not a => [.literal 9 1] ++ wireReferencePrefix 3 10 a.val ++ [.literal 11 0]
  | .and a b => [.literal 9 2] ++ wireReferencePrefix 3 10 a.val ++ wireReferencePrefix 3 11 b.val

/-- The full literal block appends the prepared record through the verified seven-instruction primitive. -/
def templateGatePrefix {l : ℕ} (g : Gate l) : Program :=
  templateGateSetup g ++ relocateProgram (templateGateSetup g).length appendGatePrefix

/-- Actual source input-map cells are 24–26; register 27 is the saved initial global wire. -/
def templateGateRecord {l : ℕ} (frame : MachineState) (g : Gate l) : GateRecord :=
  g.spliceRecord (frame.memory 27) (fun i : Fin 3 => frame.memory (24 + i.val))

/-- Origin-zero preparation cost, including the actual local addresses of reference instructions. -/
def templateGateSetupCost {l : ℕ} (frame : MachineState) : Gate l → ℕ
  | .fixed _ => 30
  | .not a => 19 + wireReferenceCost 3 10 a.val frame + 2 * wireReferenceSteps 3 a.val
  | .and a b => 11 + wireReferenceCost 3 10 a.val frame + wireReferenceSteps 3 a.val +
      wireReferenceCost 3 11 b.val frame + wireReferenceSteps 3 b.val * (1 + wireReferenceSteps 3 a.val)

def templateGateSetupResult {l : ℕ} (frame : MachineState) (g : Gate l) : MachineState :=
  let r := templateGateRecord frame g
  { ((frame.write 9 r.kind).write 10 r.first).write 11 r.second with
    pc := (templateGateSetup g).length
    elapsed := frame.elapsed + templateGateSetupCost frame g }

@[simp] theorem wireReferencePrefix_length (k dst i : ℕ) :
    (wireReferencePrefix k dst i).length = wireReferenceSteps k i := by
  unfold wireReferencePrefix wireReferenceSteps
  split <;> rfl

theorem wireReferenceSteps_le (k i : ℕ) : wireReferenceSteps k i ≤ 2 := by
  unfold wireReferenceSteps
  split <;> decide

theorem templateGateSetup_length_le {l : ℕ} (g : Gate l) : (templateGateSetup g).length ≤ 5 := by
  cases g with
  | fixed value => simp [templateGateSetup]
  | not a => have h := wireReferenceSteps_le 3 a.val; simp [templateGateSetup]; omega
  | and a b =>
      have ha := wireReferenceSteps_le 3 a.val
      have hb := wireReferenceSteps_le 3 b.val
      simp [templateGateSetup]
      omega

theorem templateGatePrefix_length_le {l : ℕ} (g : Gate l) : (templateGatePrefix g).length ≤ 12 := by
  have h := templateGateSetup_length_le g
  simpa [templateGatePrefix, appendGatePrefix] using Nat.add_le_add_right h 7

/-- Literal preparation for the actual fixed template gate. -/
theorem machineSteps_templateGateSetup_fixed (tail : Program) (oracle : Oracle) (frame : MachineState)
    {l : ℕ} (value : Bool) (hpc : frame.pc = 0) (hrun : frame.halted = false) :
    machineSteps (templateGateSetup (.fixed value : Gate l) ++ tail) oracle (templateGateSetup (.fixed value : Gate l)).length frame =
      some (templateGateSetupResult frame (.fixed value : Gate l)) := by
  cases value <;>
    simp [templateGateSetup, templateGateSetupResult, templateGateRecord, Gate.spliceRecord,
      templateGateSetupCost, machineSteps, machineStep, MachineState.write,
      instructionCost, Instruction.immediates, hpc, hrun, wordLength]

/-- Literal preparation for the actual not template gate. -/
theorem machineSteps_templateGateSetup_not (tail : Program) (oracle : Oracle) (frame : MachineState)
    {l : ℕ} (a : Fin l) (hpc : frame.pc = 0) (hrun : frame.halted = false) :
    machineSteps (templateGateSetup (.not a) ++ tail) oracle (templateGateSetup (.not a)).length frame =
      some (templateGateSetupResult frame (.not a)) := by
  have h9 : 24 + a.val ≠ 9 := by omega
  by_cases ha : a.val < 3 <;>
    simp [templateGateSetup, templateGateSetupResult, templateGateRecord, Gate.spliceRecord,
      templateGateSetupCost, wireReferencePrefix, wireReferenceSteps, wireReferenceCost,
      spliceWireIndex, machineSteps, machineStep, MachineState.write,
      instructionCost, Instruction.immediates, hpc, hrun, wordLength, ha, h9]
  all_goals try omega
  constructor
  all_goals first | omega | (funext i; by_cases hi : i = 10 <;> simp [hi, Nat.add_comm])

/-- Literal preparation for the actual and template gate. -/
theorem machineSteps_templateGateSetup_and (tail : Program) (oracle : Oracle) (frame : MachineState)
    {l : ℕ} (a b : Fin l) (hpc : frame.pc = 0) (hrun : frame.halted = false) :
    machineSteps (templateGateSetup (.and a b) ++ tail) oracle (templateGateSetup (.and a b)).length frame =
      some (templateGateSetupResult frame (.and a b)) := by
  have ha9 : 24 + a.val ≠ 9 := by omega
  have hb9 : 24 + b.val ≠ 9 := by omega
  have hb10 : 24 + b.val ≠ 10 := by omega
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;>
    simp [templateGateSetup, templateGateSetupResult, templateGateRecord, Gate.spliceRecord,
      templateGateSetupCost, wireReferencePrefix, wireReferenceSteps, wireReferenceCost,
      spliceWireIndex, machineSteps, machineStep, MachineState.write,
      instructionCost, Instruction.immediates, hpc, hrun, wordLength, ha, hb, ha9, hb9, hb10]
  all_goals try omega
  all_goals constructor
  all_goals first
    | omega
    | (funext i; by_cases h10 : i = 10 <;> by_cases h11 : i = 11 <;> simp [h10, h11, Nat.add_comm])

/-- Literal preparation executes against the caller's own input map and base register. -/
theorem machineSteps_templateGateSetup (tail : Program) (oracle : Oracle) (frame : MachineState)
    {l : ℕ} (g : Gate l) (hpc : frame.pc = 0) (hrun : frame.halted = false) :
    machineSteps (templateGateSetup g ++ tail) oracle (templateGateSetup g).length frame =
      some (templateGateSetupResult frame g) := by
  cases g with
  | fixed value => exact machineSteps_templateGateSetup_fixed tail oracle frame value hpc hrun
  | not a => exact machineSteps_templateGateSetup_not tail oracle frame a hpc hrun
  | and a b => exact machineSteps_templateGateSetup_and tail oracle frame a b hpc hrun

/-- Actual preparation costs require bounds only on input-map cells that are really read. -/
theorem templateGateSetupCost_le (frame : MachineState) {l : ℕ} (g : Gate l) (cap : ℕ)
    (hmeta : 24 + l ≤ cap) (hbase : frame.memory 27 ≤ cap)
    (hinputs : ∀ i : Fin 3, frame.memory (24 + i.val) ≤ cap) :
    templateGateSetupCost frame g ≤ 80 * wordLength cap := by
  have hp := wordLength_pos cap
  have href (dst : ℕ) (hd : dst ≤ cap) (i : Fin l) :
      wireReferenceCost 3 dst i.val frame ≤ 20 * wordLength cap := by
    apply wireReferenceCost_le_of_input_bound 3 dst i.val cap frame hd
      (by have := i.isLt; omega) ?_ hbase
    intro hi
    exact hinputs ⟨i.val, hi⟩
  cases g with
  | fixed value => simp only [templateGateSetupCost]; omega
  | not a =>
    have hc := href 10 (by omega) a
    have hs := wireReferenceSteps_le 3 a.val
    simp only [templateGateSetupCost]
    omega
  | and a b =>
    have hca := href 10 (by omega) a
    have hcb := href 11 (by omega) b
    have hsa := wireReferenceSteps_le 3 a.val
    have hsb := wireReferenceSteps_le 3 b.val
    have hm : wireReferenceSteps 3 b.val * (1 + wireReferenceSteps 3 a.val) ≤ 6 := by
      exact Nat.mul_le_mul hsb (Nat.add_le_add_left hsa 1)
    simp only [templateGateSetupCost]
    omega

/-- Finite template references stay below the current template endpoint or use a real input-map value. -/
theorem templateWireIndex_le (frame : MachineState) (l cap i : ℕ) (hi : i < l)
    (hglobal : frame.memory 27 + (l - 3) ≤ cap)
    (hinputs : ∀ j : Fin 3, frame.memory (24 + j.val) ≤ cap) :
    spliceWireIndex 3 (frame.memory 27) (fun j => frame.memory (24 + j.val)) i ≤ cap := by
  unfold spliceWireIndex
  split
  · exact hinputs _
  · omega

theorem templateGateRecord_bounds (frame : MachineState) {l : ℕ} (g : Gate l) (cap : ℕ)
    (hmeta : 24 + l ≤ cap) (hglobal : frame.memory 27 + (l - 3) ≤ cap)
    (hinputs : ∀ i : Fin 3, frame.memory (24 + i.val) ≤ cap) :
    (templateGateRecord frame g).kind ≤ cap ∧ (templateGateRecord frame g).first ≤ cap ∧
      (templateGateRecord frame g).second ≤ cap := by
  cases g with
  | fixed value => cases value <;> simp [templateGateRecord, Gate.spliceRecord]; omega
  | not a =>
    have h := templateWireIndex_le frame l cap a.val a.isLt hglobal hinputs
    simp only [templateGateRecord, Gate.spliceRecord]
    exact ⟨by omega, h, by omega⟩
  | and a b =>
    have ha := templateWireIndex_le frame l cap a.val a.isLt hglobal hinputs
    have hb := templateWireIndex_le frame l cap b.val b.isLt hglobal hinputs
    simp only [templateGateRecord, Gate.spliceRecord]
    exact ⟨by omega, ha, hb⟩

/-- Preparation changes only the three payload registers, control position and charged elapsed time. -/
theorem templateGateSetupResult_memory (frame : MachineState) {l : ℕ} (g : Gate l) (i : ℕ)
    (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11) :
    (templateGateSetupResult frame g).memory i = frame.memory i := by
  simp [templateGateSetupResult, MachineState.write, h9, h10, h11]

theorem templateGateSetupResult_payload (frame : MachineState) {l : ℕ} (g : Gate l) :
    (templateGateSetupResult frame g).memory 9 = (templateGateRecord frame g).kind ∧
    (templateGateSetupResult frame g).memory 10 = (templateGateRecord frame g).first ∧
    (templateGateSetupResult frame g).memory 11 = (templateGateRecord frame g).second := by
  simp [templateGateSetupResult, MachineState.write]

/-- Final state of actual append, with relocated control and its independently charged elapsed time. -/
def templateGateResult (frame : MachineState) {l : ℕ} (g : Gate l) (elapsed : ℕ) : MachineState :=
  (appendGateResult (templateGateSetupResult frame g) (frame.memory 8) (frame.memory 12)
    (templateGateRecord frame g)).relocate (templateGateSetup g).length elapsed

/-- Local replay resets only control/time; relocation restores these after the actual stores. -/
theorem appendGateResult_relocate_reset (frame : MachineState) (wire base : ℕ) (record : GateRecord)
    (offset elapsed : ℕ) :
    (appendGateResult { frame with pc := 0, elapsed := 0 } wire base record).relocate offset elapsed =
      (appendGateResult frame wire base record).relocate offset elapsed := by rfl

/-- Preparation and real RAM append form one finite block with all actual costs accounted for. -/
theorem machineSteps_templateGate (tail : Program) (oracle : Oracle) (frame : MachineState)
    {l : ℕ} (g : Gate l) (cap : ℕ) (hpc : frame.pc = 0) (hrun : frame.halted = false)
    (hone : frame.memory 14 = 1) (hheap : 32 ≤ frame.memory 12)
    (hheapCap : frame.memory 12 + 2 ≤ cap) (hwireCap : frame.memory 8 ≤ cap)
    (hmeta : 24 + l ≤ cap) (hglobal : frame.memory 27 + (l - 3) ≤ cap)
    (hinputs : ∀ i : Fin 3, frame.memory (24 + i.val) ≤ cap) :
    ∃ elapsed,
      machineSteps (templateGatePrefix g ++ tail) oracle (templateGatePrefix g).length frame =
        some (templateGateResult frame g elapsed) ∧
      elapsed ≤ frame.elapsed + 400 * wordLength cap := by
  let localFrame : MachineState := { templateGateSetupResult frame g with pc := 0, elapsed := 0 }
  have hlRun : localFrame.halted = false := hrun
  have hlOne : localFrame.memory 14 = 1 := by
    simpa [localFrame, templateGateSetupResult, MachineState.write] using hone
  have hlHeap : 32 ≤ localFrame.memory 12 := by
    simpa [localFrame, templateGateSetupResult, MachineState.write] using hheap
  have hl := machineSteps_appendGate_from_state [] oracle localFrame rfl hlRun hlOne hlHeap
  simp only [List.append_nil] at hl
  obtain ⟨elapsed, he, hcost⟩ := machineSteps_relocate (templateGateSetup g) appendGatePrefix tail
    (templateGateSetup g).length rfl oracle 7 _ _ hl (templateGateSetupResult frame g).elapsed
  have hentry : localFrame.relocate (templateGateSetup g).length
      (templateGateSetupResult frame g).elapsed = templateGateSetupResult frame g := by rfl
  have hl8 : localFrame.memory 8 = frame.memory 8 := by
    exact templateGateSetupResult_memory frame g 8 (by decide) (by decide) (by decide)
  have hl12 : localFrame.memory 12 = frame.memory 12 := by
    exact templateGateSetupResult_memory frame g 12 (by decide) (by decide) (by decide)
  have hlRecord : (⟨localFrame.memory 9, localFrame.memory 10, localFrame.memory 11⟩ : GateRecord) =
      templateGateRecord frame g := by
    have hp := templateGateSetupResult_payload frame g
    change (⟨(templateGateSetupResult frame g).memory 9,
      (templateGateSetupResult frame g).memory 10, (templateGateSetupResult frame g).memory 11⟩ : GateRecord) = _
    rw [hp.1, hp.2.1, hp.2.2]
  have hresult :
      (appendGateResult localFrame (localFrame.memory 8) (localFrame.memory 12)
        ⟨localFrame.memory 9, localFrame.memory 10, localFrame.memory 11⟩).relocate
          (templateGateSetup g).length elapsed = templateGateResult frame g elapsed := by
    rw [hl8, hl12, hlRecord]
    exact appendGateResult_relocate_reset (templateGateSetupResult frame g) _ _ _ _ _
  rw [hentry, hresult] at he
  have hs : machineSteps (templateGatePrefix g ++ tail) oracle (templateGateSetup g).length frame =
      some (templateGateSetupResult frame g) := by
    simpa only [templateGatePrefix, List.append_assoc] using
      machineSteps_templateGateSetup (relocateProgram (templateGateSetup g).length appendGatePrefix ++ tail)
        oracle frame g hpc hrun
  refine ⟨elapsed, ?_, ?_⟩
  · have hlen : (templateGatePrefix g).length = (templateGateSetup g).length + 7 := by
      simp [templateGatePrefix, appendGatePrefix]
    rw [hlen, machineSteps_add, hs, Option.bind_some]
    exact he
  · rw [hl8, hl12, hlRecord] at hcost
    change elapsed + 0 ≤ frame.elapsed + templateGateSetupCost frame g +
      (0 + appendGateCost (frame.memory 8) (frame.memory 12) (templateGateRecord frame g)) +
        7 * (3 * wordLength (templateGateSetup g).length) at hcost
    have hsetup := templateGateSetupCost_le frame g cap hmeta (by omega) hinputs
    have hr := templateGateRecord_bounds frame g cap hmeta hglobal hinputs
    have happend := appendGateCost_le (frame.memory 8) (frame.memory 12) (templateGateRecord frame g)
      cap hwireCap hheapCap hr.1 hr.2.1 hr.2.2
    have hlen := wordLength_mono (templateGateSetup_length_le g)
    have hfive : wordLength 5 = 3 := by decide
    rw [hfive] at hlen
    have hpos := wordLength_pos cap
    omega

/-- The actual append advances wire and heap controls while retaining every stream and buffer. -/
theorem templateGateResult_frame (frame : MachineState) {l : ℕ} (g : Gate l) (elapsed : ℕ)
    (hheap : 32 ≤ frame.memory 12) :
    (templateGateResult frame g elapsed).pc = (templateGatePrefix g).length ∧
    (templateGateResult frame g elapsed).halted = false ∧
    (templateGateResult frame g elapsed).memory 8 = frame.memory 8 + 1 ∧
    (templateGateResult frame g elapsed).memory 12 = frame.memory 12 + 3 ∧
    (templateGateResult frame g elapsed).memory 14 = 1 ∧
    (templateGateResult frame g elapsed).input = frame.input ∧
    (templateGateResult frame g elapsed).answer = frame.answer ∧
    (templateGateResult frame g elapsed).outputRev = frame.outputRev ∧
    (templateGateResult frame g elapsed).queryRev = frame.queryRev ∧
    (templateGateResult frame g elapsed).queriesRev = frame.queriesRev ∧
    (templateGateResult frame g elapsed).elapsed = elapsed := by
  simp [templateGateResult, MachineState.relocate, templateGatePrefix, appendGatePrefix,
    appendGateResult, appendGateInput, templateGateSetupResult, MachineState.write,
    show (14 : ℕ) ≠ frame.memory 12 by omega,
    show (14 : ℕ) ≠ frame.memory 12 + 1 by omega,
    show (14 : ℕ) ≠ frame.memory 12 + 2 by omega]

/-- Outside the six payload/control registers, the actual memory is exactly the three-cell append. -/
theorem templateGateResult_memory (frame : MachineState) {l : ℕ} (g : Gate l) (elapsed i : ℕ)
    (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11) (h12 : i ≠ 12) (h14 : i ≠ 14) :
    (templateGateResult frame g elapsed).memory i =
      storeWordsMemory frame.memory (frame.memory 12) (templateGateRecord frame g).words i := by
  change (appendGateResult (templateGateSetupResult frame g) (frame.memory 8) (frame.memory 12)
    (templateGateRecord frame g)).memory i = _
  rw [appendGateResult_memory _ _ _ _ _ h8 h9 h10 h11 h12 h14]
  exact storeWordsMemory_congr_at _ _ _ _ i (templateGateSetupResult_memory frame g i h9 h10 h11)

/-- Disjoint metadata/input-map cells remain exactly their caller values. -/
theorem templateGateResult_memory_outside (frame : MachineState) {l : ℕ} (g : Gate l)
    (elapsed i : ℕ) (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11)
    (h12 : i ≠ 12) (h14 : i ≠ 14) (hi : i < frame.memory 12 ∨ frame.memory 12 + 3 ≤ i) :
    (templateGateResult frame g elapsed).memory i = frame.memory i := by
  rw [templateGateResult_memory frame g elapsed i h8 h9 h10 h11 h12 h14]
  exact storeWordsMemory_outside _ _ _ _ (by simpa only [GateRecord.words_length] using hi)

/-- The record computation uses only the saved global base and the three actual input-map cells. -/
theorem templateGateRecord_congr (frame other : MachineState) {l : ℕ} (g : Gate l)
    (hb : frame.memory 27 = other.memory 27)
    (hi : ∀ i : Fin 3, frame.memory (24 + i.val) = other.memory (24 + i.val)) :
    templateGateRecord frame g = templateGateRecord other g := by
  unfold templateGateRecord
  rw [hb]
  exact congrArg (g.spliceRecord (other.memory 27)) (funext hi)

end Autoformalization.ReLUQuadrature
