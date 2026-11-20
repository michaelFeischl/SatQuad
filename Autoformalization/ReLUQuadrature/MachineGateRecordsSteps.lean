module

public import Autoformalization.ReLUQuadrature.CircuitGateEmitter
public import Autoformalization.ReLUQuadrature.GateRecords
public import Autoformalization.ReLUQuadrature.MachineBlockExecution
public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineProgramExtension

/-! Concrete dispatch layout and actual instruction phases for RAM gate-record serialization. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Controls12–15 are pointer/count/one/kind; payloads9/10 and scratch11 belong to the emitters. -/
def gateRecordsReadInstructions : Program :=
  [.literal 14 1,
    .branchZero 13 30, .load 15 12, .add 12 12 14,
    .load 9 12, .add 12 12 14, .load 10 12, .add 12 12 14,
    .branchZero 15 24, .sub 15 15 14, .branchZero 15 18]

/-- Fixed30-instruction loop; all three inlined blocks are the previously verified literal emitters. -/
def gateRecordsOutputPrefix : Program :=
  gateRecordsReadInstructions ++ relocateProgram 11 andGateInstructions ++ [.jump 28] ++
    relocateProgram 18 notGateInstructions ++ [.jump 28] ++
    relocateProgram 24 fixedGateInstructions ++ [.sub 13 13 14, .jump 1]

@[simp] theorem gateRecordsOutputPrefix_length : gateRecordsOutputPrefix.length = 30 := by decide

/-- Common phase state, retaining the original heap and arbitrary buffers outside the output sink. -/
def gateRecordsState (frame : MachineState)
    (pc pointer remaining kind a b scratch cost : ℕ) (bytes : List Bool) : MachineState :=
  { frame with
    pc := pc
    memory := fun i => if i = 9 then a else if i = 10 then b else if i = 11 then scratch else
      if i = 12 then pointer else if i = 13 then remaining else if i = 14 then 1 else
      if i = 15 then kind else frame.memory i
    outputRev := bytes.reverse ++ frame.outputRev
    elapsed := cost
    halted := false }

/-- The caller supplies only a pointer and record count; initialization is a real instruction. -/
def gateRecordsEntry (frame : MachineState) (pointer count : ℕ) : MachineState :=
  { frame with
    pc := 0
    memory := fun i => if i = 12 then pointer else if i = 13 then count else frame.memory i
    halted := false }

/-- The actual register initialization costs9 and executes before the loop's first test. -/
theorem machineSteps_gateRecords_init (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count : ℕ) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 1 (gateRecordsEntry frame pointer count) =
      some (gateRecordsState frame 1 pointer count (frame.memory 15) (frame.memory 9)
        (frame.memory 10) (frame.memory 11) (frame.elapsed + 9) []) := by
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    gateRecordsEntry, gateRecordsState, MachineState.write, instructionCost,
    Instruction.immediates, wordLength]
  funext i
  by_cases h9 : i = 9 <;> by_cases h10 : i = 10 <;> by_cases h11 : i = 11 <;>
    by_cases h12 : i = 12 <;> by_cases h13 : i = 13 <;> by_cases h14 : i = 14 <;>
    by_cases h15 : i = 15 <;> simp_all

/-- Exact cost of the successful loop test, kind load and first pointer increment. -/
def gateRecordsReadHeadCost (pointer count kind : ℕ) : ℕ :=
  47 + wordLength count + 2 * wordLength pointer + wordLength kind

/-- Exact cost of the remaining two loads and pointer increments. -/
def gateRecordsReadTailCost (pointer a b : ℕ) : ℕ :=
  73 + 2 * wordLength (pointer + 1) + 2 * wordLength (pointer + 2) + wordLength a + wordLength b

/-- Successful loop test and kind read use the actual heap cell; heap addresses do not alias controls. -/
theorem machineSteps_gateRecords_read_head (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count oldKind a b scratch cost kind : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hk : frame.memory pointer = kind) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 3
      (gateRecordsState frame 1 pointer (count + 1) oldKind a b scratch cost bytes) =
      some (gateRecordsState frame 4 (pointer + 1) (count + 1) kind a b scratch
        (cost + gateRecordsReadHeadCost pointer (count + 1) kind) bytes) := by
  have h9 : pointer ≠ 9 := by omega
  have h10 : pointer ≠ 10 := by omega
  have h11 : pointer ≠ 11 := by omega
  have h12 : pointer ≠ 12 := by omega
  have h13 : pointer ≠ 13 := by omega
  have h14 : pointer ≠ 14 := by omega
  have h15 : pointer ≠ 15 := by omega
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    gateRecordsState, MachineState.write, instructionCost, Instruction.immediates,
    gateRecordsReadHeadCost, wordLength, h9, h10, h11, h12, h13, h14, h15, hk]
  constructor
  · funext i
    by_cases hi9 : i = 9 <;> by_cases hi10 : i = 10 <;> by_cases hi11 : i = 11 <;>
      by_cases hi12 : i = 12 <;> by_cases hi13 : i = 13 <;> by_cases hi14 : i = 14 <;>
      by_cases hi15 : i = 15 <;> simp_all
  · omega

/-- Two actual instructions load the left payload and advance the pointer. -/
theorem machineSteps_gateRecords_read_left (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count kind oldA oldB scratch cost a : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hload : frame.memory (pointer + 1) = a) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 2
      (gateRecordsState frame 4 (pointer + 1) count kind oldA oldB scratch cost bytes) =
      some (gateRecordsState frame 6 (pointer + 2) count kind a oldB scratch
        (cost + (36 + 2 * wordLength (pointer + 1) + wordLength a)) bytes) := by
  have hp9 : pointer + 1 ≠ 9 := by omega
  have hp10 : pointer + 1 ≠ 10 := by omega
  have hp11 : pointer + 1 ≠ 11 := by omega
  have hp12 : pointer + 1 ≠ 12 := by omega
  have hp13 : pointer + 1 ≠ 13 := by omega
  have hp14 : pointer + 1 ≠ 14 := by omega
  have hp15 : pointer + 1 ≠ 15 := by omega
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    gateRecordsState, MachineState.write, instructionCost, Instruction.immediates,
    wordLength, Nat.add_assoc, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hload]
  constructor
  · funext i
    by_cases hi9 : i = 9
    · simp [hi9]
    by_cases hi10 : i = 10
    · simp [hi10]
    by_cases hi11 : i = 11
    · simp [hi11]
    by_cases hi12 : i = 12
    · simp [hi12]
    by_cases hi13 : i = 13
    · simp [hi13]
    by_cases hi14 : i = 14
    · simp [hi14]
    by_cases hi15 : i = 15
    · simp [hi15]
    simp [hi9, hi10, hi11, hi12, hi13, hi14, hi15]
  · omega

/-- Two actual instructions load the right payload and advance the pointer. -/
theorem machineSteps_gateRecords_read_right (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count kind a oldB scratch cost b : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hload : frame.memory (pointer + 2) = b) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 2
      (gateRecordsState frame 6 (pointer + 2) count kind a oldB scratch cost bytes) =
      some (gateRecordsState frame 8 (pointer + 3) count kind a b scratch
        (cost + (37 + 2 * wordLength (pointer + 2) + wordLength b)) bytes) := by
  have hp9 : pointer + 2 ≠ 9 := by omega
  have hp10 : pointer + 2 ≠ 10 := by omega
  have hp11 : pointer + 2 ≠ 11 := by omega
  have hp12 : pointer + 2 ≠ 12 := by omega
  have hp13 : pointer + 2 ≠ 13 := by omega
  have hp14 : pointer + 2 ≠ 14 := by omega
  have hp15 : pointer + 2 ≠ 15 := by omega
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    gateRecordsState, MachineState.write, instructionCost, Instruction.immediates,
    wordLength, Nat.add_assoc, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hload]
  constructor
  · funext i
    by_cases hi9 : i = 9
    · simp [hi9]
    by_cases hi10 : i = 10
    · simp [hi10]
    by_cases hi11 : i = 11
    · simp [hi11]
    by_cases hi12 : i = 12
    · simp [hi12]
    by_cases hi13 : i = 13
    · simp [hi13]
    by_cases hi14 : i = 14
    · simp [hi14]
    by_cases hi15 : i = 15
    · simp [hi15]
    simp [hi9, hi10, hi11, hi12, hi13, hi14, hi15]
  · omega

/-- Payload loads read the next two actual RAM cells and finish the three-cell advance. -/
theorem machineSteps_gateRecords_read_tail (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count kind oldA oldB scratch cost a b : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (ha : frame.memory (pointer + 1) = a)
    (hb : frame.memory (pointer + 2) = b) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 4
      (gateRecordsState frame 4 (pointer + 1) count kind oldA oldB scratch cost bytes) =
      some (gateRecordsState frame 8 (pointer + 3) count kind a b scratch
        (cost + gateRecordsReadTailCost pointer a b) bytes) := by
  change machineSteps _ _ (2 + 2) _ = _
  rw [machineSteps_add, machineSteps_gateRecords_read_left tail oracle frame pointer count kind
    oldA oldB scratch cost a bytes hp ha, Option.bind_some,
    machineSteps_gateRecords_read_right tail oracle frame pointer count kind a oldB scratch _ b bytes hp hb]
  congr 2
  unfold gateRecordsReadTailCost
  omega

/-- The final decrement and jump return to the actual loop head. -/
theorem machineSteps_gateRecords_finish (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count kind a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 2
      (gateRecordsState frame 28 pointer (count + 1) kind a b scratch cost bytes) =
      some (gateRecordsState frame 1 pointer count kind a b scratch
        (cost + (38 + wordLength (count + 1))) bytes) := by
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    relocateProgram, andGateInstructions, notGateInstructions, fixedGateInstructions,
    gateRecordsState, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  constructor
  · funext i
    by_cases hi9 : i = 9
    · simp [hi9]
    by_cases hi10 : i = 10
    · simp [hi10]
    by_cases hi11 : i = 11
    · simp [hi11]
    by_cases hi12 : i = 12
    · simp [hi12]
    by_cases hi13 : i = 13
    · simp [hi13]
    by_cases hi14 : i = 14
    · simp [hi14]
    by_cases hi15 : i = 15
    · simp [hi15]
    simp [hi9, hi10, hi11, hi12, hi13, hi14, hi15]
  · omega

/-- Count zero exits before any RAM access, retaining arbitrary payload and scratch values. -/
theorem machineSteps_gateRecords_zero (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer kind a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 1
      (gateRecordsState frame 1 pointer 0 kind a b scratch cost bytes) =
      some (gateRecordsState frame 30 pointer 0 kind a b scratch (cost + 15) bytes) := by
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    gateRecordsState, instructionCost, Instruction.immediates, wordLength]

/-- Actual tag dispatch for the fixed record. -/
theorem machineSteps_gateRecords_dispatch_fixed (tail : Program) (oracle : Oracle)
    (frame : MachineState) (pointer count a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 1
      (gateRecordsState frame 8 pointer count 0 a b scratch cost bytes) =
      some (gateRecordsState frame 24 pointer count 0 a b scratch (cost + 20) bytes) := by
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    gateRecordsState, MachineState.write, instructionCost, Instruction.immediates, wordLength]

/-- Actual tag dispatch for the not record. -/
theorem machineSteps_gateRecords_dispatch_not (tail : Program) (oracle : Oracle)
    (frame : MachineState) (pointer count a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 3
      (gateRecordsState frame 8 pointer count 1 a b scratch cost bytes) =
      some (gateRecordsState frame 18 pointer count 0 a b scratch (cost + 64) bytes) := by
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    gateRecordsState, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  funext i
  by_cases hi9 : i = 9
  · simp [hi9]
  by_cases hi10 : i = 10
  · simp [hi10]
  by_cases hi11 : i = 11
  · simp [hi11]
  by_cases hi12 : i = 12
  · simp [hi12]
  by_cases hi13 : i = 13
  · simp [hi13]
  by_cases hi14 : i = 14
  · simp [hi14]
  by_cases hi15 : i = 15
  · simp [hi15]
  simp [hi9, hi10, hi11, hi12, hi13, hi14, hi15]

/-- Actual tag dispatch for the and record. -/
theorem machineSteps_gateRecords_dispatch_and (tail : Program) (oracle : Oracle)
    (frame : MachineState) (pointer count a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 3
      (gateRecordsState frame 8 pointer count 2 a b scratch cost bytes) =
      some (gateRecordsState frame 11 pointer count 1 a b scratch (cost + 66) bytes) := by
  simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
    gateRecordsState, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  funext i
  by_cases hi9 : i = 9
  · simp [hi9]
  by_cases hi10 : i = 10
  · simp [hi10]
  by_cases hi11 : i = 11
  · simp [hi11]
  by_cases hi12 : i = 12
  · simp [hi12]
  by_cases hi13 : i = 13
  · simp [hi13]
  by_cases hi14 : i = 14
  · simp [hi14]
  by_cases hi15 : i = 15
  · simp [hi15]
  simp [hi9, hi10, hi11, hi12, hi13, hi14, hi15]

/-- Both nonconstant emitter exits execute a real jump to the shared loop footer. -/
theorem machineSteps_gateRecords_jump (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pc pointer count kind a b scratch cost : ℕ) (bytes : List Bool) (hpc : pc = 17 ∨ pc = 23) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 1
      (gateRecordsState frame pc pointer count kind a b scratch cost bytes) =
      some (gateRecordsState frame 28 pointer count kind a b scratch (cost + 17) bytes) := by
  rcases hpc with rfl | rfl <;>
    simp [machineSteps, machineStep, gateRecordsOutputPrefix, gateRecordsReadInstructions,
      relocateProgram, andGateInstructions, notGateInstructions, fixedGateInstructions,
      gateRecordsState, instructionCost, Instruction.immediates, wordLength]

/-- The emitter's input convention makes no additional changes to this already initialized frame. -/
theorem gateRecordInputState_gateRecordsState (frame : MachineState)
    (pointer count kind a b scratch cost : ℕ) (bytes : List Bool) :
    gateRecordInputState (gateRecordsState frame 0 pointer count kind a b scratch cost bytes) a b =
      gateRecordsState frame 0 pointer count kind a b scratch cost bytes := by
  simp only [gateRecordInputState, gateRecordsState, MachineState.mk.injEq, true_and,
    and_true]
  funext i
  by_cases h9 : i = 9 <;> by_cases h10 : i = 10 <;> simp [h9, h10]

/-- Exact frame identification for reuse of the literal gate-emitter output theorem. -/
theorem gateRecordOutputState_gateRecordsState (frame : MachineState)
    (pointer count kind a b oldScratch scratch cost pc : ℕ) (bytes emitted : List Bool) :
    gateRecordOutputState (gateRecordsState frame 0 pointer count kind a b oldScratch 0 bytes)
      a b pc scratch cost emitted =
      gateRecordsState frame pc pointer count kind a b scratch cost (bytes ++ emitted) := by
  simp only [gateRecordOutputState, gateRecordsState, List.reverse_append, List.append_assoc,
    Nat.zero_add, MachineState.mk.injEq, true_and, and_true]
  funext i
  by_cases h9 : i = 9 <;> by_cases h10 : i = 10 <;> by_cases h11 : i = 11 <;>
    simp [h9, h10, h11]

/-- Relocation replaces only the origin and the separately accumulated actual elapsed cost. -/
theorem gateRecordsState_relocate (frame : MachineState)
    (pc pointer count kind a b scratch cost offset elapsed : ℕ) (bytes : List Bool) :
    (gateRecordsState frame pc pointer count kind a b scratch cost bytes).relocate offset elapsed =
      gateRecordsState frame (offset + pc) pointer count kind a b scratch elapsed bytes := rfl

/-- Reuse an actual local emitter run inside the fixed dispatch layout, charging relocation. -/
theorem machineSteps_gateRecords_inline (pre block suffix : Program) (offset steps : ℕ)
    (hlen : pre.length = offset) (oracle : Oracle) (frame : MachineState)
    (pointer count kind a b oldScratch newScratch cost localCost : ℕ) (bytes emitted : List Bool)
    (hlocal : machineSteps block oracle steps
      (gateRecordInputState (gateRecordsState frame 0 pointer count kind a b oldScratch 0 bytes) a b) =
      some (gateRecordOutputState (gateRecordsState frame 0 pointer count kind a b oldScratch 0 bytes)
        a b steps newScratch localCost emitted)) :
    ∃ elapsed,
      machineSteps (pre ++ relocateProgram offset block ++ suffix) oracle steps
        (gateRecordsState frame offset pointer count kind a b oldScratch cost bytes) =
        some (gateRecordsState frame (offset + steps) pointer count kind a b newScratch elapsed
          (bytes ++ emitted)) ∧
      elapsed ≤ cost + localCost + steps * (3 * wordLength offset) := by
  rw [gateRecordInputState_gateRecordsState, gateRecordOutputState_gateRecordsState] at hlocal
  obtain ⟨elapsed, he, hc⟩ := machineSteps_relocate pre block suffix offset hlen oracle steps
    _ _ hlocal cost
  refine ⟨elapsed, ?_, ?_⟩
  · simpa only [gateRecordsState_relocate, Nat.add_zero] using he
  · change elapsed + 0 ≤ cost + localCost + steps * (3 * wordLength offset) at hc
    simpa only [Nat.add_zero] using hc

/-- Actual inlined AND emitter, with its changed instruction-address costs included. -/
theorem machineSteps_gateRecords_emit_and (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count kind a b scratch cost : ℕ) (bytes : List Bool) :
    ∃ elapsed,
      machineSteps (gateRecordsOutputPrefix ++ tail) oracle 6
        (gateRecordsState frame 11 pointer count kind a b scratch cost bytes) =
        some (gateRecordsState frame 17 pointer count kind a b 0 elapsed (bytes ++ andGateBytes a b)) ∧
      elapsed ≤ cost + andGateEmitCost a b + 72 := by
  let suffix := [.jump 28] ++ relocateProgram 18 notGateInstructions ++ [.jump 28] ++
    relocateProgram 24 fixedGateInstructions ++ [.sub 13 13 14, .jump 1] ++ tail
  have hl := machineSteps_andGate [] oracle
    (gateRecordsState frame 0 pointer count kind a b scratch 0 bytes) a b
  simp only [List.append_nil] at hl
  have h := machineSteps_gateRecords_inline gateRecordsReadInstructions andGateInstructions suffix
    11 6 (by decide) oracle frame pointer count kind a b scratch 0 cost (andGateEmitCost a b)
    bytes (andGateBytes a b) hl
  simpa [suffix, gateRecordsOutputPrefix, List.append_assoc, wordLength] using h

/-- Actual inlined NOT emitter, with the exact same registers and record bytes. -/
theorem machineSteps_gateRecords_emit_not (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count kind a b scratch cost : ℕ) (bytes : List Bool) :
    ∃ elapsed,
      machineSteps (gateRecordsOutputPrefix ++ tail) oracle 5
        (gateRecordsState frame 18 pointer count kind a b scratch cost bytes) =
        some (gateRecordsState frame 23 pointer count kind a b 1 elapsed (bytes ++ notGateBytes a)) ∧
      elapsed ≤ cost + notGateEmitCost a + 75 := by
  let pre := gateRecordsReadInstructions ++ relocateProgram 11 andGateInstructions ++ [.jump 28]
  let suffix := [.jump 28] ++ relocateProgram 24 fixedGateInstructions ++ [.sub 13 13 14, .jump 1] ++ tail
  have hl := machineSteps_notGate [] oracle
    (gateRecordsState frame 0 pointer count kind a b scratch 0 bytes) a
  simp only [List.append_nil] at hl
  have h := machineSteps_gateRecords_inline pre notGateInstructions suffix
    18 5 (by decide) oracle frame pointer count kind a b scratch 1 cost (notGateEmitCost a)
    bytes (notGateBytes a) hl
  simpa [pre, suffix, gateRecordsOutputPrefix, List.append_assoc, wordLength] using h

/-- Actual inlined fixed emitter, including a constant with no primary inputs. -/
theorem machineSteps_gateRecords_emit_fixed (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count kind b scratch cost : ℕ) (value : Bool) (bytes : List Bool) :
    ∃ elapsed,
      machineSteps (gateRecordsOutputPrefix ++ tail) oracle 4
        (gateRecordsState frame 24 pointer count kind value.toNat b scratch cost bytes) =
        some (gateRecordsState frame 28 pointer count kind value.toNat b 0 elapsed
          (bytes ++ fixedGateBytes value)) ∧
      elapsed ≤ cost + 102 := by
  let pre := gateRecordsReadInstructions ++ relocateProgram 11 andGateInstructions ++ [.jump 28] ++
    relocateProgram 18 notGateInstructions ++ [.jump 28]
  let suffix := [.sub 13 13 14, .jump 1] ++ tail
  have hl := machineSteps_fixedGate [] oracle
    (gateRecordsState frame 0 pointer count kind value.toNat b scratch 0 bytes) value
  simp only [List.append_nil] at hl
  have h := machineSteps_gateRecords_inline pre fixedGateInstructions suffix
    24 4 (by decide) oracle frame pointer count kind value.toNat b scratch 0 cost 42
    bytes (fixedGateBytes value) hl
  simpa [pre, suffix, gateRecordsOutputPrefix, List.append_assoc, wordLength, Nat.add_assoc] using h

/-- All three RAM cells are read before dispatch, with exact pointer advance and real cost. -/
theorem machineSteps_gateRecords_read (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer count oldKind oldA oldB scratch cost : ℕ) (r : GateRecord) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hk : frame.memory pointer = r.kind)
    (ha : frame.memory (pointer + 1) = r.first) (hb : frame.memory (pointer + 2) = r.second) :
    machineSteps (gateRecordsOutputPrefix ++ tail) oracle 7
      (gateRecordsState frame 1 pointer (count + 1) oldKind oldA oldB scratch cost bytes) =
      some (gateRecordsState frame 8 (pointer + 3) (count + 1) r.kind r.first r.second scratch
        (cost + gateRecordsReadHeadCost pointer (count + 1) r.kind +
          gateRecordsReadTailCost pointer r.first r.second) bytes) := by
  change machineSteps _ _ (3 + 4) _ = _
  rw [machineSteps_add, machineSteps_gateRecords_read_head tail oracle frame pointer count
    oldKind oldA oldB scratch cost r.kind bytes hp hk, Option.bind_some,
    machineSteps_gateRecords_read_tail tail oracle frame pointer (count + 1) r.kind oldA oldB
      scratch _ r.first r.second bytes hp ha hb]

/-- Real heap reads and small pointer arithmetic have linear word-length cost. -/
theorem gateRecordsReadCost_le (pointer count : ℕ) (r : GateRecord) (cap : ℕ)
    (hp : pointer + 2 ≤ cap) (hc : count ≤ cap) (hk : r.kind ≤ cap)
    (ha : r.first ≤ cap) (hb : r.second ≤ cap) :
    gateRecordsReadHeadCost pointer count r.kind + gateRecordsReadTailCost pointer r.first r.second ≤
      130 * wordLength cap := by
  have hp0 := wordLength_mono (show pointer ≤ cap by omega)
  have hp1 := wordLength_mono (show pointer + 1 ≤ cap by omega)
  have hp2 := wordLength_mono hp
  have hcw := wordLength_mono hc
  have hkw := wordLength_mono hk
  have haw := wordLength_mono ha
  have hbw := wordLength_mono hb
  have hpos := wordLength_pos cap
  unfold gateRecordsReadHeadCost gateRecordsReadTailCost
  omega

/-- The scratch value left by the actual chosen gate-emitter block. -/
def Gate.outputScratch {n : ℕ} : Gate n → ℕ
  | .not _ => 1
  | _ => 0

/-- One complete actual loop iteration for a typed gate stored in the three heap cells. -/
theorem machineSteps_gateRecords_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    {n : ℕ} (g : Gate n) (pointer count oldKind oldA oldB scratch cost cap : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hpcap : pointer + 3 ≤ cap) (hcount : count + 1 ≤ cap)
    (hkind : g.toRecord.kind ≤ cap) (haCap : g.toRecord.first ≤ cap) (hbCap : g.toRecord.second ≤ cap)
    (hk : frame.memory pointer = g.toRecord.kind)
    (ha : frame.memory (pointer + 1) = g.toRecord.first)
    (hb : frame.memory (pointer + 2) = g.toRecord.second) :
    ∃ steps elapsed,
      steps ≤ 19 ∧
      machineSteps (gateRecordsOutputPrefix ++ tail) oracle steps
        (gateRecordsState frame 1 pointer (count + 1) oldKind oldA oldB scratch cost bytes) =
        some (gateRecordsState frame 1 (pointer + 3) count (g.toRecord.kind - 1)
          g.toRecord.first g.toRecord.second g.outputScratch elapsed (bytes ++ g.encode)) ∧
      elapsed ≤ cost + 500 * wordLength cap := by
  let readCost := cost + gateRecordsReadHeadCost pointer (count + 1) g.toRecord.kind +
    gateRecordsReadTailCost pointer g.toRecord.first g.toRecord.second
  have hr := machineSteps_gateRecords_read tail oracle frame pointer count oldKind oldA oldB
    scratch cost g.toRecord bytes hp hk ha hb
  have hread := gateRecordsReadCost_le pointer (count + 1) g.toRecord cap (by omega)
    hcount hkind haCap hbCap
  have hcw := wordLength_mono hcount
  have hpos := wordLength_pos cap
  cases g with
  | fixed value =>
    simp only [Gate.toRecord, Gate.outputScratch] at hr ⊢
    obtain ⟨elapsed, he, hcost⟩ := machineSteps_gateRecords_emit_fixed tail oracle frame
      (pointer + 3) (count + 1) 0 0 scratch (readCost + 20) value bytes
    dsimp only [readCost, Gate.toRecord] at he
    refine ⟨14, elapsed + (38 + wordLength (count + 1)), by decide, ?_, ?_⟩
    · change machineSteps _ _ (7 + (1 + (4 + 2))) _ = _
      rw [machineSteps_add, hr, Option.bind_some, machineSteps_add,
        machineSteps_gateRecords_dispatch_fixed, Option.bind_some, machineSteps_add, he,
        Option.bind_some, machineSteps_gateRecords_finish]
      rfl
    · dsimp only [readCost] at hcost
      omega
  | not a =>
    simp only [Gate.toRecord, Gate.outputScratch] at hr ⊢
    obtain ⟨elapsed, he, hcost⟩ := machineSteps_gateRecords_emit_not tail oracle frame
      (pointer + 3) (count + 1) 0 a.val 0 scratch (readCost + 64) bytes
    dsimp only [readCost, Gate.toRecord] at he
    have hgCost := notGateEmitCost_le a.val cap haCap
    refine ⟨18, elapsed + 17 + (38 + wordLength (count + 1)), by decide, ?_, ?_⟩
    · change machineSteps _ _ (7 + (3 + (5 + (1 + 2)))) _ = _
      rw [machineSteps_add, hr, Option.bind_some, machineSteps_add,
        machineSteps_gateRecords_dispatch_not, Option.bind_some, machineSteps_add, he,
        Option.bind_some, machineSteps_add, machineSteps_gateRecords_jump _ _ _ _ _ _ _ _ _ _ _ _
          (Or.inr rfl), Option.bind_some, machineSteps_gateRecords_finish]
      rfl
    · dsimp only [readCost] at hcost
      omega
  | and a b =>
    simp only [Gate.toRecord, Gate.outputScratch] at hr ⊢
    obtain ⟨elapsed, he, hcost⟩ := machineSteps_gateRecords_emit_and tail oracle frame
      (pointer + 3) (count + 1) 1 a.val b.val scratch (readCost + 66) bytes
    dsimp only [readCost, Gate.toRecord] at he
    have hgCost := andGateEmitCost_le a.val b.val cap haCap hbCap
    refine ⟨19, elapsed + 17 + (38 + wordLength (count + 1)), by decide, ?_, ?_⟩
    · change machineSteps _ _ (7 + (3 + (6 + (1 + 2)))) _ = _
      rw [machineSteps_add, hr, Option.bind_some, machineSteps_add,
        machineSteps_gateRecords_dispatch_and, Option.bind_some, machineSteps_add, he,
        Option.bind_some, machineSteps_add, machineSteps_gateRecords_jump _ _ _ _ _ _ _ _ _ _ _ _
          (Or.inl rfl), Option.bind_some, machineSteps_gateRecords_finish]
      rfl
    · dsimp only [readCost] at hcost
      omega

end Autoformalization.ReLUQuadrature
