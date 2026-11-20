module

public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.GateRecords
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize

/-! Actual RAM append of one canonical gate record, advancing the current wire number. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def appendGatePrefix : Program :=
  [.store 12 9, .add 12 12 14, .store 12 10, .add 12 12 14,
   .store 12 11, .add 12 12 14, .add 8 8 14]

def appendGateInput (frame : MachineState) (wire base : ℕ) (record : GateRecord) : MachineState :=
  let s := ((frame.write 8 wire).write 9 record.kind).write 10 record.first
  let s := ((s.write 11 record.second).write 12 base).write 14 1
  { s with pc := 0, halted := false }

def appendGateCost (wire base : ℕ) (record : GateRecord) : ℕ :=
  119+2*wordLength base+2*wordLength (base+1)+2*wordLength (base+2)+
    wordLength record.kind+wordLength record.first+wordLength record.second+wordLength wire

def appendGateResult (frame : MachineState) (wire base : ℕ) (record : GateRecord) : MachineState :=
  let s := appendGateInput frame wire base record
  let s := (s.write base record.kind).write 12 (base+1)
  let s := (s.write (base+1) record.first).write 12 (base+2)
  let s := (s.write (base+2) record.second).write 12 (base+3)
  { s.write 8 (wire+1) with
    pc := 7
    elapsed := frame.elapsed+appendGateCost wire base record }

private def storeAdvanceCost (pc src base value : ℕ) : ℕ :=
  20+wordLength src+wordLength pc+2*wordLength (pc+1)+wordLength (pc+2)+
    2*wordLength base+wordLength value

private theorem machineSteps_storeAdvance (program : Program) (oracle : Oracle)
    (s : MachineState) (pc src base value : ℕ) (hb : 32 ≤ base)
    (hfetch : program[pc]? = some (.store 12 src))
    (hnext : program[pc+1]? = some (.add 12 12 14))
    (hpc : s.pc=pc) (hhalt : s.halted=false)
    (hptr : s.memory 12=base) (hone : s.memory 14=1) (hv : s.memory src=value) :
    machineSteps program oracle 2 s =
      some { (s.write base value).write 12 (base+1) with
        pc := pc+2, elapsed := s.elapsed+storeAdvanceCost pc src base value } := by
  have h12b : (12 : ℕ) ≠ base := by omega
  have h14b : (14 : ℕ) ≠ base := by omega
  let u := { s.write base value with
    pc := pc+1
    elapsed := s.elapsed+instructionCost oracle (.store 12 src) s }
  have hs : machineStep program oracle s = some u := by
    simp [machineStep, hpc, hhalt, hfetch, hptr, hv, u, MachineState.write]
  have hup : u.memory 12=base := by simp [u, MachineState.write, h12b, hptr]
  have huo : u.memory 14=1 := by simp [u, MachineState.write, h14b, hone]
  have huPC : u.pc=pc+1 := rfl
  have huHalt : u.halted=false := hhalt
  have ht : machineStep program oracle u =
      some { u.write 12 (base+1) with
        pc := pc+2
        elapsed := u.elapsed+instructionCost oracle (.add 12 12 14) u } := by
    simp [machineStep, huPC, huHalt, hnext, hup, huo, MachineState.write, Nat.add_assoc]
  have hc : instructionCost oracle (.store 12 src) s +
      instructionCost oracle (.add 12 12 14) u = storeAdvanceCost pc src base value := by
    simp only [instructionCost, Instruction.immediates, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hpc, huPC, hptr, hv, hup, huo]
    clear hs ht hfetch hnext hpc hhalt hptr hone hv hup huo huPC huHalt
    norm_num [storeAdvanceCost, wordLength, Nat.add_assoc]
    omega
  simp only [machineSteps, hs, Option.bind_some, ht]
  simp only [u, MachineState.write]
  congr 2
  exact (Nat.add_assoc _ _ _).trans (congrArg (s.elapsed + ·) hc)

theorem machineSteps_appendGate (tail : Program) (oracle : Oracle) (frame : MachineState)
    (wire base : ℕ) (hb : 32 ≤ base) (record : GateRecord) :
    machineSteps (appendGatePrefix ++ tail) oracle 7 (appendGateInput frame wire base record) =
      some (appendGateResult frame wire base record) := by
  let s0 := appendGateInput frame wire base record
  let s1 := { (s0.write base record.kind).write 12 (base+1) with
    pc := 2, elapsed := s0.elapsed+storeAdvanceCost 0 9 base record.kind }
  let s2 := { (s1.write (base+1) record.first).write 12 (base+2) with
    pc := 4, elapsed := s1.elapsed+storeAdvanceCost 2 10 (base+1) record.first }
  let s3 := { (s2.write (base+2) record.second).write 12 (base+3) with
    pc := 6, elapsed := s2.elapsed+storeAdvanceCost 4 11 (base+2) record.second }
  have h1 : machineSteps (appendGatePrefix ++ tail) oracle 2 s0 = some s1 := by
    apply machineSteps_storeAdvance _ oracle s0 0 9 base record.kind hb rfl rfl rfl
    all_goals simp [s0, appendGateInput, MachineState.write]
  have h2 : machineSteps (appendGatePrefix ++ tail) oracle 2 s1 = some s2 := by
    apply machineSteps_storeAdvance _ oracle s1 2 10 (base+1) record.first (by omega) rfl rfl rfl
    all_goals simp [s1, s0, appendGateInput, MachineState.write,
      show (10 : ℕ) ≠ base by omega, show (14 : ℕ) ≠ base by omega]
  have h3 : machineSteps (appendGatePrefix ++ tail) oracle 2 s2 = some s3 := by
    apply machineSteps_storeAdvance _ oracle s2 4 11 (base+2) record.second (by omega) rfl rfl rfl
    all_goals simp [s2, s1, s0, appendGateInput, MachineState.write,
      show (11 : ℕ) ≠ base by omega, show (14 : ℕ) ≠ base by omega,
      show (11 : ℕ) ≠ base+1 by omega, show (14 : ℕ) ≠ base+1 by omega]
  change machineSteps (appendGatePrefix ++ tail) oracle (2+(2+(2+1))) s0 = _
  rw [machineSteps_add, h1, Option.bind_some, machineSteps_add, h2, Option.bind_some,
    machineSteps_add, h3, Option.bind_some]
  simp [machineSteps, machineStep, appendGatePrefix, s3, s2, s1, s0, appendGateInput,
    appendGateResult, MachineState.write, instructionCost, Instruction.immediates,
    storeAdvanceCost, appendGateCost, wordLength,
    show (8 : ℕ) ≠ base by omega, show (14 : ℕ) ≠ base by omega,
    show (8 : ℕ) ≠ base+1 by omega, show (14 : ℕ) ≠ base+1 by omega,
    show (8 : ℕ) ≠ base+2 by omega, show (14 : ℕ) ≠ base+2 by omega]
  omega

theorem appendGateCost_le (wire base : ℕ) (record : GateRecord) (N : ℕ)
    (hw : wire ≤ N) (hb : base+2 ≤ N) (hk : record.kind ≤ N)
    (ha : record.first ≤ N) (hz : record.second ≤ N) :
    appendGateCost wire base record ≤ 129*wordLength N := by
  have h0 := wordLength_mono (show base ≤ N by omega)
  have h1 := wordLength_mono (show base+1 ≤ N by omega)
  have h2 := wordLength_mono hb
  have h3 := wordLength_mono hw
  have h4 := wordLength_mono hk
  have h5 := wordLength_mono ha
  have h6 := wordLength_mono hz
  have hp := wordLength_pos N
  unfold appendGateCost
  omega

theorem appendGateResult_frame (frame : MachineState) (wire base : ℕ) (hb : 32 ≤ base)
    (record : GateRecord) :
    let t := appendGateResult frame wire base record
    t.pc = 7 ∧ t.halted = false ∧ t.memory 8 = wire+1 ∧ t.memory 12 = base+3 ∧
    t.memory 14 = 1 ∧ t.input = frame.input ∧ t.answer = frame.answer ∧
    t.outputRev = frame.outputRev ∧ t.queryRev = frame.queryRev ∧
    t.queriesRev = frame.queriesRev ∧ t.elapsed = frame.elapsed+appendGateCost wire base record := by
  simp [appendGateResult, appendGateInput, MachineState.write,
    show (14 : ℕ) ≠ base by omega, show (14 : ℕ) ≠ base+1 by omega,
    show (14 : ℕ) ≠ base+2 by omega]

theorem appendGateResult_memory (frame : MachineState) (wire base : ℕ) (record : GateRecord)
    (a : ℕ) (h8 : a ≠ 8) (h9 : a ≠ 9) (h10 : a ≠ 10) (h11 : a ≠ 11)
    (h12 : a ≠ 12) (h14 : a ≠ 14) :
    (appendGateResult frame wire base record).memory a =
      storeWordsMemory frame.memory base record.words a := by
  simp [appendGateResult, appendGateInput, MachineState.write, storeWordsMemory,
    GateRecord.words, h8, h9, h10, h11, h12, h14, Nat.add_assoc]

/-- Actual caller entry reads its own registers, rather than assuming uncharged register loads. -/
theorem appendGateInput_eq (frame : MachineState) (hp : frame.pc=0)
    (hr : frame.halted=false) (hone : frame.memory 14=1) :
    appendGateInput frame (frame.memory 8) (frame.memory 12)
      ⟨frame.memory 9, frame.memory 10, frame.memory 11⟩ = frame := by
  simp only [appendGateInput, MachineState.write]
  congr 1
  · exact hp.symm
  · funext a
    by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> by_cases h10 : a=10 <;>
      by_cases h11 : a=11 <;> by_cases h12 : a=12 <;> by_cases h14 : a=14 <;>
      simp_all
  · exact hr.symm

theorem machineSteps_appendGate_from_state (tail : Program) (oracle : Oracle)
    (frame : MachineState) (hp : frame.pc=0) (hr : frame.halted=false)
    (hone : frame.memory 14=1) (hb : 32 ≤ frame.memory 12) :
    machineSteps (appendGatePrefix ++ tail) oracle 7 frame =
      some (appendGateResult frame (frame.memory 8) (frame.memory 12)
        ⟨frame.memory 9, frame.memory 10, frame.memory 11⟩) := by
  simpa only [appendGateInput_eq frame hp hr hone] using
    machineSteps_appendGate tail oracle frame (frame.memory 8) (frame.memory 12) hb
      ⟨frame.memory 9, frame.memory 10, frame.memory 11⟩

end Autoformalization.ReLUQuadrature
