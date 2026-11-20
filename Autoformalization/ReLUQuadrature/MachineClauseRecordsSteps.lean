module

public import Autoformalization.ReLUQuadrature.ClauseSerialization
public import Autoformalization.ReLUQuadrature.MachineBlockExecution
public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineProgramExtension

/-! Concrete instruction phases for RAM gate-record traversal into the actual CNF query stream. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Controls12–15 are pointer/count/one/kind; payloads9/10 and scratch11 belong to the emitters. -/
def clauseRecordsReadInstructions : Program :=
  [.literal 14 1,
    .branchZero 13 60, .load 15 12, .add 12 12 14,
    .load 9 12, .add 12 12 14, .load 10 12, .add 12 12 14,
    .branchZero 15 53, .sub 15 15 14, .branchZero 15 38]

/-- Fixed60-instruction loop; all three inlined blocks are the previously verified literal emitters. -/
def clauseRecordsQueryPrefix : Program :=
  clauseRecordsReadInstructions ++ relocateProgram 11 andClauseInstructions ++ [.jump 57] ++
    relocateProgram 38 notClauseInstructions ++ [.jump 57] ++
    relocateProgram 53 fixedClauseInstructions ++ [.add 8 8 14, .sub 13 13 14, .jump 1]

@[simp] theorem clauseRecordsQueryPrefix_length : clauseRecordsQueryPrefix.length = 60 := by decide

/-- Common phase state, retaining the original heap and arbitrary buffers outside the query sink. -/
def clauseRecordsState (frame : MachineState) (wire : ℕ)
    (pc pointer remaining kind a b scratch cost : ℕ) (bytes : List Bool) : MachineState :=
  { frame with
    pc := pc
    memory := fun i => if i = 8 then wire else if i = 9 then a else if i = 10 then b else if i = 11 then scratch else
      if i = 12 then pointer else if i = 13 then remaining else if i = 14 then 1 else
      if i = 15 then kind else frame.memory i
    queryRev := bytes.reverse ++ frame.queryRev
    elapsed := cost
    halted := false }

/-- The caller supplies a wire index, pointer and record count; initialization is a real instruction. -/
def clauseRecordsEntry (frame : MachineState) (wire : ℕ) (pointer count : ℕ) : MachineState :=
  { frame with
    pc := 0
    memory := fun i => if i = 8 then wire else if i = 12 then pointer else if i = 13 then count else frame.memory i
    halted := false }

/-- The actual register initialization costs9 and executes before the loop's first test. -/
theorem machineSteps_clauseRecords_init (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pointer count : ℕ) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 1 (clauseRecordsEntry frame wire pointer count) =
      some (clauseRecordsState frame wire 1 pointer count (frame.memory 15) (frame.memory 9)
        (frame.memory 10) (frame.memory 11) (frame.elapsed + 9) []) := by
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    clauseRecordsEntry, clauseRecordsState, MachineState.write, instructionCost,
    Instruction.immediates, wordLength]
  funext i
  by_cases h8 : i = 8 <;> by_cases h9 : i = 9 <;> by_cases h10 : i = 10 <;> by_cases h11 : i = 11 <;>
    by_cases h12 : i = 12 <;> by_cases h13 : i = 13 <;> by_cases h14 : i = 14 <;>
    by_cases h15 : i = 15 <;> simp_all

/-- Exact cost of the successful loop test, kind load and first pointer increment. -/
def clauseRecordsReadHeadCost (pointer count kind : ℕ) : ℕ :=
  48 + wordLength count + 2 * wordLength pointer + wordLength kind

/-- Exact cost of the remaining two loads and pointer increments. -/
def clauseRecordsReadTailCost (pointer a b : ℕ) : ℕ :=
  73 + 2 * wordLength (pointer + 1) + 2 * wordLength (pointer + 2) + wordLength a + wordLength b

/-- Successful loop test and kind read use the actual heap cell; heap addresses do not alias controls. -/
theorem machineSteps_clauseRecords_read_head (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pointer count oldKind a b scratch cost kind : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hk : frame.memory pointer = kind) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 3
      (clauseRecordsState frame wire 1 pointer (count + 1) oldKind a b scratch cost bytes) =
      some (clauseRecordsState frame wire 4 (pointer + 1) (count + 1) kind a b scratch
        (cost + clauseRecordsReadHeadCost pointer (count + 1) kind) bytes) := by
  have h8 : pointer ≠ 8 := by omega
  have h9 : pointer ≠ 9 := by omega
  have h10 : pointer ≠ 10 := by omega
  have h11 : pointer ≠ 11 := by omega
  have h12 : pointer ≠ 12 := by omega
  have h13 : pointer ≠ 13 := by omega
  have h14 : pointer ≠ 14 := by omega
  have h15 : pointer ≠ 15 := by omega
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    clauseRecordsState, MachineState.write, instructionCost, Instruction.immediates,
    clauseRecordsReadHeadCost, wordLength, h8, h9, h10, h11, h12, h13, h14, h15, hk]
  constructor
  · funext i
    by_cases hi8 : i = 8
    · simp [hi8]
    by_cases hi9 : i = 9 <;> by_cases hi10 : i = 10 <;> by_cases hi11 : i = 11 <;>
      by_cases hi12 : i = 12 <;> by_cases hi13 : i = 13 <;> by_cases hi14 : i = 14 <;>
      by_cases hi15 : i = 15 <;> simp_all
  · omega

/-- Two actual instructions load the left payload and advance the pointer. -/
theorem machineSteps_clauseRecords_read_left (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pointer count kind oldA oldB scratch cost a : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hload : frame.memory (pointer + 1) = a) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 2
      (clauseRecordsState frame wire 4 (pointer + 1) count kind oldA oldB scratch cost bytes) =
      some (clauseRecordsState frame wire 6 (pointer + 2) count kind a oldB scratch
        (cost + (36 + 2 * wordLength (pointer + 1) + wordLength a)) bytes) := by
  have hp8 : pointer + 1 ≠ 8 := by omega
  have hp9 : pointer + 1 ≠ 9 := by omega
  have hp10 : pointer + 1 ≠ 10 := by omega
  have hp11 : pointer + 1 ≠ 11 := by omega
  have hp12 : pointer + 1 ≠ 12 := by omega
  have hp13 : pointer + 1 ≠ 13 := by omega
  have hp14 : pointer + 1 ≠ 14 := by omega
  have hp15 : pointer + 1 ≠ 15 := by omega
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    clauseRecordsState, MachineState.write, instructionCost, Instruction.immediates,
    wordLength, Nat.add_assoc, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hload]
  constructor
  · funext i
    by_cases hi8 : i = 8
    · simp [hi8]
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
    simp [hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15]
  · omega

/-- Two actual instructions load the right payload and advance the pointer. -/
theorem machineSteps_clauseRecords_read_right (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pointer count kind a oldB scratch cost b : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hload : frame.memory (pointer + 2) = b) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 2
      (clauseRecordsState frame wire 6 (pointer + 2) count kind a oldB scratch cost bytes) =
      some (clauseRecordsState frame wire 8 (pointer + 3) count kind a b scratch
        (cost + (37 + 2 * wordLength (pointer + 2) + wordLength b)) bytes) := by
  have hp8 : pointer + 2 ≠ 8 := by omega
  have hp9 : pointer + 2 ≠ 9 := by omega
  have hp10 : pointer + 2 ≠ 10 := by omega
  have hp11 : pointer + 2 ≠ 11 := by omega
  have hp12 : pointer + 2 ≠ 12 := by omega
  have hp13 : pointer + 2 ≠ 13 := by omega
  have hp14 : pointer + 2 ≠ 14 := by omega
  have hp15 : pointer + 2 ≠ 15 := by omega
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    clauseRecordsState, MachineState.write, instructionCost, Instruction.immediates,
    wordLength, Nat.add_assoc, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hload]
  constructor
  · funext i
    by_cases hi8 : i = 8
    · simp [hi8]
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
    simp [hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15]
  · omega

/-- Payload loads read the next two actual RAM cells and finish the three-cell advance. -/
theorem machineSteps_clauseRecords_read_tail (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pointer count kind oldA oldB scratch cost a b : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (ha : frame.memory (pointer + 1) = a)
    (hb : frame.memory (pointer + 2) = b) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 4
      (clauseRecordsState frame wire 4 (pointer + 1) count kind oldA oldB scratch cost bytes) =
      some (clauseRecordsState frame wire 8 (pointer + 3) count kind a b scratch
        (cost + clauseRecordsReadTailCost pointer a b) bytes) := by
  change machineSteps _ _ (2 + 2) _ = _
  rw [machineSteps_add, machineSteps_clauseRecords_read_left tail oracle frame wire pointer count kind
    oldA oldB scratch cost a bytes hp ha, Option.bind_some,
    machineSteps_clauseRecords_read_right tail oracle frame wire pointer count kind a oldB scratch _ b bytes hp hb]
  congr 2
  unfold clauseRecordsReadTailCost
  omega


/-- The final decrement and jump return to the actual loop head. -/
theorem machineSteps_clauseRecords_finish (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pointer count kind a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 3
      (clauseRecordsState frame wire 57 pointer (count + 1) kind a b scratch cost bytes) =
      some (clauseRecordsState frame (wire + 1) 1 pointer count kind a b scratch
        (cost + (69 + wordLength wire + wordLength (count + 1))) bytes) := by
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    relocateProgram, andClauseInstructions, notClauseInstructions, fixedClauseInstructions,
    clauseRecordsState, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  constructor
  · funext i
    by_cases hi8 : i = 8
    · simp [hi8]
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
    simp [hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15]
  · omega

/-- Count zero exits before any RAM access, retaining arbitrary payload and scratch values. -/
theorem machineSteps_clauseRecords_zero (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pointer kind a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 1
      (clauseRecordsState frame wire 1 pointer 0 kind a b scratch cost bytes) =
      some (clauseRecordsState frame wire 60 pointer 0 kind a b scratch (cost + 16) bytes) := by
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    clauseRecordsState, instructionCost, Instruction.immediates, wordLength]

/-- Actual tag dispatch for the fixed record. -/
theorem machineSteps_clauseRecords_dispatch_fixed (tail : Program) (oracle : Oracle)
    (frame : MachineState) (wire : ℕ) (pointer count a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 1
      (clauseRecordsState frame wire 8 pointer count 0 a b scratch cost bytes) =
      some (clauseRecordsState frame wire 53 pointer count 0 a b scratch (cost + 21) bytes) := by
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    clauseRecordsState, MachineState.write, instructionCost, Instruction.immediates, wordLength]

/-- Actual tag dispatch for the not record. -/
theorem machineSteps_clauseRecords_dispatch_not (tail : Program) (oracle : Oracle)
    (frame : MachineState) (wire : ℕ) (pointer count a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 3
      (clauseRecordsState frame wire 8 pointer count 1 a b scratch cost bytes) =
      some (clauseRecordsState frame wire 38 pointer count 0 a b scratch (cost + 66) bytes) := by
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    clauseRecordsState, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  funext i
  by_cases hi8 : i = 8
  · simp [hi8]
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
  simp [hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15]

/-- Actual tag dispatch for the and record. -/
theorem machineSteps_clauseRecords_dispatch_and (tail : Program) (oracle : Oracle)
    (frame : MachineState) (wire : ℕ) (pointer count a b scratch cost : ℕ) (bytes : List Bool) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 3
      (clauseRecordsState frame wire 8 pointer count 2 a b scratch cost bytes) =
      some (clauseRecordsState frame wire 11 pointer count 1 a b scratch (cost + 68) bytes) := by
  simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
    clauseRecordsState, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  funext i
  by_cases hi8 : i = 8
  · simp [hi8]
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
  simp [hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15]

/-- Both nonconstant emitter exits execute a real jump to the shared loop footer. -/
theorem machineSteps_clauseRecords_jump (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pc pointer count kind a b scratch cost : ℕ) (bytes : List Bool) (hpc : pc = 37 ∨ pc = 52) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 1
      (clauseRecordsState frame wire pc pointer count kind a b scratch cost bytes) =
      some (clauseRecordsState frame wire 57 pointer count kind a b scratch (cost + 20) bytes) := by
  rcases hpc with rfl | rfl <;>
    simp [machineSteps, machineStep, clauseRecordsQueryPrefix, clauseRecordsReadInstructions,
      relocateProgram, andClauseInstructions, notClauseInstructions, fixedClauseInstructions,
      clauseRecordsState, instructionCost, Instruction.immediates, wordLength]


/-- The actual emitter inputs already occupy registers8–10. -/
theorem andClauseInputState_clauseRecordsState (frame : MachineState)
    (wire pointer count kind a b scratch cost : ℕ) (bytes : List Bool) :
    andClauseInputState (clauseRecordsState frame wire 0 pointer count kind a b scratch cost bytes)
      wire a b = clauseRecordsState frame wire 0 pointer count kind a b scratch cost bytes := by
  simp only [andClauseInputState, clauseRecordsState, MachineState.mk.injEq, true_and, and_true]
  funext i
  by_cases h8 : i=8 <;> by_cases h9 : i=9 <;> by_cases h10 : i=10 <;> simp [h8,h9,h10]

/-- Local emitter output agrees with the query-prefix frame. -/
theorem andClauseWorkState_clauseRecordsState (frame : MachineState)
    (wire pointer count kind a b oldScratch scratch cost pc : ℕ) (bytes emitted : List Bool) :
    andClauseWorkState (clauseRecordsState frame wire 0 pointer count kind a b oldScratch 0 bytes)
      wire a b pc scratch cost emitted =
      clauseRecordsState frame wire pc pointer count kind a b scratch cost (bytes ++ emitted) := by
  simp only [andClauseWorkState, clauseRecordsState, List.reverse_append, List.append_assoc,
    Nat.zero_add, MachineState.mk.injEq, true_and, and_true]
  funext i
  by_cases h8 : i=8 <;> by_cases h9 : i=9 <;> by_cases h10 : i=10 <;>
    by_cases h11 : i=11 <;> simp [h8,h9,h10,h11]

theorem clauseRecordsState_relocate (frame : MachineState)
    (wire pc pointer count kind a b scratch cost offset elapsed : ℕ) (bytes : List Bool) :
    (clauseRecordsState frame wire pc pointer count kind a b scratch cost bytes).relocate offset elapsed =
      clauseRecordsState frame wire (offset+pc) pointer count kind a b scratch elapsed bytes := rfl

/-- Reuse only actual local successful emitter runs, charging the real relocation overhead. -/
theorem machineSteps_clauseRecords_inline (pre block suffix : Program) (offset steps : ℕ)
    (hlen : pre.length=offset) (oracle : Oracle) (frame : MachineState)
    (wire pointer count kind a b oldScratch newScratch cost localCost : ℕ) (bytes emitted : List Bool)
    (hlocal : machineSteps block oracle steps
      (andClauseInputState (clauseRecordsState frame wire 0 pointer count kind a b oldScratch 0 bytes)
        wire a b) =
      some (andClauseWorkState (clauseRecordsState frame wire 0 pointer count kind a b oldScratch 0 bytes)
        wire a b steps newScratch localCost emitted)) :
    ∃ elapsed,
      machineSteps (pre ++ relocateProgram offset block ++ suffix) oracle steps
        (clauseRecordsState frame wire offset pointer count kind a b oldScratch cost bytes) =
        some (clauseRecordsState frame wire (offset+steps) pointer count kind a b newScratch elapsed
          (bytes++emitted)) ∧
      elapsed ≤ cost+localCost+steps*(3*wordLength offset) := by
  rw [andClauseInputState_clauseRecordsState, andClauseWorkState_clauseRecordsState] at hlocal
  obtain ⟨elapsed,he,hc⟩ := machineSteps_relocate pre block suffix offset hlen oracle steps
    _ _ hlocal cost
  refine ⟨elapsed,?_,?_⟩
  · simpa only [clauseRecordsState_relocate, Nat.add_zero] using he
  · change elapsed+0 ≤ cost+localCost+steps*(3*wordLength offset) at hc
    simpa only [Nat.add_zero] using hc

/-- The actual26-instruction AND block at PC11. -/
theorem machineSteps_clauseRecords_emit_and (tail : Program) (oracle : Oracle) (frame : MachineState)
    (wire pointer count kind a b scratch cost : ℕ) (bytes : List Bool) :
    ∃ elapsed,
      machineSteps (clauseRecordsQueryPrefix++tail) oracle 26
        (clauseRecordsState frame wire 11 pointer count kind a b scratch cost bytes) =
        some (clauseRecordsState frame wire 37 pointer count kind a b 0 elapsed
          (bytes++andClauseBytes wire a b)) ∧
      elapsed ≤ cost+andClauseEmitCost wire a b+312 := by
  let suffix := [.jump 57] ++ relocateProgram 38 notClauseInstructions ++ [.jump 57] ++
    relocateProgram 53 fixedClauseInstructions ++ [.add 8 8 14,.sub 13 13 14,.jump 1] ++ tail
  have hl := machineSteps_andClauses [] oracle
    (clauseRecordsState frame wire 0 pointer count kind a b scratch 0 bytes) wire a b
  simp only [List.append_nil, andClauseOutputState] at hl
  have h := machineSteps_clauseRecords_inline clauseRecordsReadInstructions andClauseInstructions suffix
    11 26 (by decide) oracle frame wire pointer count kind a b scratch 0 cost
    (andClauseEmitCost wire a b) bytes (andClauseBytes wire a b) hl
  simpa [suffix,clauseRecordsQueryPrefix,List.append_assoc,wordLength] using h

/-- The actual14-instruction NOT block at PC38. -/
theorem machineSteps_clauseRecords_emit_not (tail : Program) (oracle : Oracle) (frame : MachineState)
    (wire pointer count kind a b scratch cost : ℕ) (bytes : List Bool) :
    ∃ elapsed,
      machineSteps (clauseRecordsQueryPrefix++tail) oracle 14
        (clauseRecordsState frame wire 38 pointer count kind a b scratch cost bytes) =
        some (clauseRecordsState frame wire 52 pointer count kind a b 0 elapsed
          (bytes++notClauseBytes wire a)) ∧
      elapsed ≤ cost+notClauseEmitCost wire a+252 := by
  let pre := clauseRecordsReadInstructions ++ relocateProgram 11 andClauseInstructions ++ [.jump 57]
  let suffix := [.jump 57] ++ relocateProgram 53 fixedClauseInstructions ++
    [.add 8 8 14,.sub 13 13 14,.jump 1] ++ tail
  have hl := machineSteps_notClauses [] oracle
    (clauseRecordsState frame wire 0 pointer count kind a b scratch 0 bytes) wire a
  simp only [List.append_nil,notClauseOutputState,unaryClauseInputState,unaryClauseWorkState] at hl
  change machineSteps notClauseInstructions oracle 14
    (andClauseInputState _ wire a b) = some (andClauseWorkState _ wire a b 14 0
      (notClauseEmitCost wire a) (notClauseBytes wire a)) at hl
  have h := machineSteps_clauseRecords_inline pre notClauseInstructions suffix
    38 14 (by decide) oracle frame wire pointer count kind a b scratch 0 cost
    (notClauseEmitCost wire a) bytes (notClauseBytes wire a) hl
  simpa [pre,suffix,clauseRecordsQueryPrefix,List.append_assoc,wordLength] using h

/-- The actual four-instruction unit-clause block at PC53. -/
theorem machineSteps_clauseRecords_emit_fixed (tail : Program) (oracle : Oracle) (frame : MachineState)
    (wire pointer count kind b scratch cost : ℕ) (value : Bool) (bytes : List Bool) :
    ∃ elapsed,
      machineSteps (clauseRecordsQueryPrefix++tail) oracle 4
        (clauseRecordsState frame wire 53 pointer count kind value.toNat b scratch cost bytes) =
        some (clauseRecordsState frame wire 57 pointer count kind value.toNat b 1 elapsed
          (bytes++fixedClauseBytes wire value)) ∧
      elapsed ≤ cost+fixedClauseEmitCost wire+72 := by
  let pre := clauseRecordsReadInstructions ++ relocateProgram 11 andClauseInstructions ++ [.jump 57] ++
    relocateProgram 38 notClauseInstructions ++ [.jump 57]
  let suffix := [.add 8 8 14,.sub 13 13 14,.jump 1] ++ tail
  have hl := machineSteps_fixedClause [] oracle
    (clauseRecordsState frame wire 0 pointer count kind value.toNat b scratch 0 bytes) wire value
  simp only [List.append_nil,fixedClauseOutputState,unaryClauseInputState,unaryClauseWorkState] at hl
  change machineSteps fixedClauseInstructions oracle 4
    (andClauseInputState _ wire value.toNat b) = some (andClauseWorkState _ wire value.toNat b 4 1
      (fixedClauseEmitCost wire) (fixedClauseBytes wire value)) at hl
  have h := machineSteps_clauseRecords_inline pre fixedClauseInstructions suffix
    53 4 (by decide) oracle frame wire pointer count kind value.toNat b scratch 1 cost
    (fixedClauseEmitCost wire) bytes (fixedClauseBytes wire value) hl
  simpa [pre,suffix,clauseRecordsQueryPrefix,List.append_assoc,wordLength] using h

/-- All three RAM cells are read before dispatch, with exact pointer advance and real cost. -/
theorem machineSteps_clauseRecords_read (tail : Program) (oracle : Oracle) (frame : MachineState) (wire : ℕ)
    (pointer count oldKind oldA oldB scratch cost : ℕ) (r : GateRecord) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hk : frame.memory pointer = r.kind)
    (ha : frame.memory (pointer + 1) = r.first) (hb : frame.memory (pointer + 2) = r.second) :
    machineSteps (clauseRecordsQueryPrefix ++ tail) oracle 7
      (clauseRecordsState frame wire 1 pointer (count + 1) oldKind oldA oldB scratch cost bytes) =
      some (clauseRecordsState frame wire 8 (pointer + 3) (count + 1) r.kind r.first r.second scratch
        (cost + clauseRecordsReadHeadCost pointer (count + 1) r.kind +
          clauseRecordsReadTailCost pointer r.first r.second) bytes) := by
  change machineSteps _ _ (3 + 4) _ = _
  rw [machineSteps_add, machineSteps_clauseRecords_read_head tail oracle frame wire pointer count
    oldKind oldA oldB scratch cost r.kind bytes hp hk, Option.bind_some,
    machineSteps_clauseRecords_read_tail tail oracle frame wire pointer (count + 1) r.kind oldA oldB
      scratch _ r.first r.second bytes hp ha hb]

/-- Real heap reads and small pointer arithmetic have linear word-length cost. -/
theorem clauseRecordsReadCost_le (pointer count : ℕ) (r : GateRecord) (cap : ℕ)
    (hp : pointer + 2 ≤ cap) (hc : count ≤ cap) (hk : r.kind ≤ cap)
    (ha : r.first ≤ cap) (hb : r.second ≤ cap) :
    clauseRecordsReadHeadCost pointer count r.kind + clauseRecordsReadTailCost pointer r.first r.second ≤
      131 * wordLength cap := by
  have hp0 := wordLength_mono (show pointer ≤ cap by omega)
  have hp1 := wordLength_mono (show pointer + 1 ≤ cap by omega)
  have hp2 := wordLength_mono hp
  have hcw := wordLength_mono hc
  have hkw := wordLength_mono hk
  have haw := wordLength_mono ha
  have hbw := wordLength_mono hb
  have hpos := wordLength_pos cap
  unfold clauseRecordsReadHeadCost clauseRecordsReadTailCost
  omega


/-- Scratch register left by the selected literal clause emitter. -/
def Gate.clauseScratch {n : ℕ} : Gate n → ℕ
  | .fixed _ => 1
  | _ => 0

/-- One real loop iteration reads a typed gate and emits all of its CNF clauses. -/
theorem machineSteps_clauseRecords_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    {n : ℕ} (g : Gate n) (pointer count oldKind oldA oldB scratch cost cap : ℕ) (bytes : List Bool)
    (hp : 32 ≤ pointer) (hpcap : pointer+3 ≤ cap) (hcount : count+1 ≤ cap) (hwire : n ≤ cap)
    (hkind : g.toRecord.kind ≤ cap) (haCap : g.toRecord.first ≤ cap) (hbCap : g.toRecord.second ≤ cap)
    (hk : frame.memory pointer=g.toRecord.kind)
    (ha : frame.memory (pointer+1)=g.toRecord.first)
    (hb : frame.memory (pointer+2)=g.toRecord.second) :
    ∃ steps elapsed,
      steps ≤ 40 ∧
      machineSteps (clauseRecordsQueryPrefix++tail) oracle steps
        (clauseRecordsState frame n 1 pointer (count+1) oldKind oldA oldB scratch cost bytes) =
        some (clauseRecordsState frame (n+1) 1 (pointer+3) count (g.toRecord.kind-1)
          g.toRecord.first g.toRecord.second g.clauseScratch elapsed (bytes++g.clauseBits)) ∧
      elapsed ≤ cost+1200*wordLength cap := by
  let readCost := cost+clauseRecordsReadHeadCost pointer (count+1) g.toRecord.kind+
    clauseRecordsReadTailCost pointer g.toRecord.first g.toRecord.second
  have hr := machineSteps_clauseRecords_read tail oracle frame n pointer count oldKind oldA oldB
    scratch cost g.toRecord bytes hp hk ha hb
  have hread := clauseRecordsReadCost_le pointer (count+1) g.toRecord cap (by omega)
    hcount hkind haCap hbCap
  have hcw := wordLength_mono hcount
  have hnw := wordLength_mono hwire
  have hpos := wordLength_pos cap
  cases g with
  | fixed value =>
    simp only [Gate.toRecord,Gate.clauseScratch] at hr ⊢
    obtain ⟨elapsed,he,hcost⟩ := machineSteps_clauseRecords_emit_fixed tail oracle frame n
      (pointer+3) (count+1) 0 0 scratch (readCost+21) value bytes
    dsimp only [readCost,Gate.toRecord] at he
    have hgCost := fixedClauseEmitCost_le n cap hwire
    refine ⟨15,elapsed+(69+wordLength n+wordLength (count+1)),by decide,?_,?_⟩
    · change machineSteps _ _ (7+(1+(4+3))) _ = _
      rw [machineSteps_add,hr,Option.bind_some,machineSteps_add,
        machineSteps_clauseRecords_dispatch_fixed,Option.bind_some,machineSteps_add,he,
        Option.bind_some,machineSteps_clauseRecords_finish]
      rfl
    · dsimp only [readCost] at hcost
      omega
  | not a =>
    simp only [Gate.toRecord,Gate.clauseScratch] at hr ⊢
    obtain ⟨elapsed,he,hcost⟩ := machineSteps_clauseRecords_emit_not tail oracle frame n
      (pointer+3) (count+1) 0 a.val 0 scratch (readCost+66) bytes
    dsimp only [readCost,Gate.toRecord] at he
    have hgCost := notClauseEmitCost_le n a.val cap hwire haCap
    refine ⟨28,elapsed+20+(69+wordLength n+wordLength (count+1)),by decide,?_,?_⟩
    · change machineSteps _ _ (7+(3+(14+(1+3)))) _ = _
      rw [machineSteps_add,hr,Option.bind_some,machineSteps_add,
        machineSteps_clauseRecords_dispatch_not,Option.bind_some,machineSteps_add,he,
        Option.bind_some,machineSteps_add,machineSteps_clauseRecords_jump _ _ _ _ _ _ _ _ _ _ _ _ _
          (Or.inr rfl),Option.bind_some,machineSteps_clauseRecords_finish]
      rfl
    · dsimp only [readCost] at hcost
      omega
  | and a b =>
    simp only [Gate.toRecord,Gate.clauseScratch] at hr ⊢
    obtain ⟨elapsed,he,hcost⟩ := machineSteps_clauseRecords_emit_and tail oracle frame n
      (pointer+3) (count+1) 1 a.val b.val scratch (readCost+68) bytes
    dsimp only [readCost,Gate.toRecord] at he
    have hgCost := andClauseEmitCost_le n a.val b.val cap hwire haCap hbCap
    refine ⟨40,elapsed+20+(69+wordLength n+wordLength (count+1)),by decide,?_,?_⟩
    · change machineSteps _ _ (7+(3+(26+(1+3)))) _ = _
      rw [machineSteps_add,hr,Option.bind_some,machineSteps_add,
        machineSteps_clauseRecords_dispatch_and,Option.bind_some,machineSteps_add,he,
        Option.bind_some,machineSteps_add,machineSteps_clauseRecords_jump _ _ _ _ _ _ _ _ _ _ _ _ _
          (Or.inl rfl),Option.bind_some,machineSteps_clauseRecords_finish]
      rfl
    · dsimp only [readCost] at hcost
      omega

end Autoformalization.ReLUQuadrature
