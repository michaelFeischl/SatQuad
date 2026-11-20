module

public import Autoformalization.ReLUQuadrature.MachineClog
public import Autoformalization.ReLUQuadrature.MachineMultiply
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Fixed instruction layout and elementary stages of source bit-budget computation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Save the source header, compute the ceiling log and product, write B in20, restore the header.
The code is fixed before every network. Exit29 is nonhalting; heap addresses32 and above are untouched. -/
def computeWidthPrefix : Program :=
  [.copy 16 0, .copy 17 1, .copy 18 2, .copy 19 3,
   .copy 4 14, .literal 5 0, .literal 6 1,
   .branchZero 4 11, .shiftRight 4 4, .add 5 5 6, .jump 7,
   .copy 0 13, .add 1 18 5, .literal 2 0, .literal 3 1,
   .branchZero 1 22, .bitAnd 4 1 3, .branchZero 4 19, .add 2 2 0,
   .shiftRight 1 1, .shiftLeft 0 0, .jump 15,
   .add 2 2 16, .literal 4 2, .add 20 2 4,
   .copy 0 16, .copy 1 17, .copy 2 18, .copy 3 19]

def computeWidthEntry (frame : MachineState) : MachineState :=
  { frame with pc := 0, halted := false }

def computeWidthSaveCost (frame : MachineState) : ℕ :=
  48 + wordLength (frame.memory 0) + wordLength (frame.memory 1) +
    wordLength (frame.memory 2) + wordLength (frame.memory 3)

def computeWidthSaved (frame : MachineState) : MachineState :=
  { ((((frame.write 16 (frame.memory 0)).write 17 (frame.memory 1)).write 18 (frame.memory 2)).write 19 (frame.memory 3)) with
    pc := 4
    elapsed := frame.elapsed + computeWidthSaveCost frame
    halted := false }

/-- Exact four real saves; no source field is supplied by a free input initialization. -/
theorem machineSteps_computeWidth_save (tail : Program) (oracle : Oracle) (frame : MachineState) :
    machineSteps (computeWidthPrefix ++ tail) oracle 4 (computeWidthEntry frame) =
      some (computeWidthSaved frame) := by
  simp [machineSteps, machineStep, computeWidthPrefix, computeWidthEntry, computeWidthSaved,
    computeWidthSaveCost, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

/-- Actual state at the relocated ceiling-log loop entry. -/
def computeWidthClogInput (frame : MachineState) : MachineState :=
  (bitLengthState (computeWidthSaved frame) (frame.memory 14) 0
    (frame.elapsed + computeWidthSaveCost frame + 39 + wordLength (frame.memory 14))).relocate 7
      (frame.elapsed + computeWidthSaveCost frame + 39 + wordLength (frame.memory 14))

theorem machineSteps_computeWidth_clogPrepare (tail : Program) (oracle : Oracle) (frame : MachineState) :
    machineSteps (computeWidthPrefix ++ tail) oracle 3 (computeWidthSaved frame) =
      some (computeWidthClogInput frame) := by
  simp [machineSteps, machineStep, computeWidthPrefix, computeWidthSaved, computeWidthClogInput,
    bitLengthState, MachineState.relocate, MachineState.write,
    instructionCost, Instruction.immediates, wordLength]
  constructor
  · funext a
    by_cases h4 : a = 4
    · simp [h4]
    by_cases h5 : a = 5
    · simp [h5]
    by_cases h6 : a = 6
    · simp [h6]
    simp [h4, h5, h6]
  · omega

def computeWidthMultiplyPrepareCost (s : MachineState) : ℕ :=
  60 + wordLength (s.memory 13) + wordLength (s.memory 18) + wordLength (s.memory 5)

/-- The actual multiply operands are read from the saved precision, computed log, and depth cells. -/
def computeWidthMultiplyInput (s : MachineState) : MachineState :=
  (multiplyState s 0 (s.memory 13) (s.memory 18 + s.memory 5) 0 (s.memory 4)
    (s.elapsed + computeWidthMultiplyPrepareCost s)).relocate 15
      (s.elapsed + computeWidthMultiplyPrepareCost s)

theorem machineSteps_computeWidth_multiplyPrepare (tail : Program) (oracle : Oracle) (s : MachineState) :
    machineSteps (computeWidthPrefix ++ tail) oracle 4 { s with pc := 11, halted := false } =
      some (computeWidthMultiplyInput s) := by
  simp [machineSteps, machineStep, computeWidthPrefix, computeWidthMultiplyInput,
    computeWidthMultiplyPrepareCost, multiplyState, MachineState.relocate, MachineState.write,
    instructionCost, Instruction.immediates, wordLength]
  constructor
  · funext a
    by_cases h0 : a = 0
    · simp [h0]
    by_cases h1 : a = 1
    · simp [h1]
    by_cases h2 : a = 2
    · simp [h2]
    by_cases h3 : a = 3
    · simp [h3]
    by_cases h4 : a = 4
    · simp [h4]
    simp [h0, h1, h2, h3, h4]
  · omega

def computeWidthWriteCost (s : MachineState) : ℕ :=
  63 + wordLength (s.memory 2) + wordLength (s.memory 16) +
    wordLength (s.memory 2 + s.memory 16)

def computeWidthWritten (s : MachineState) : MachineState :=
  { ((s.write 2 (s.memory 2 + s.memory 16)).write 4 2).write 20 (s.memory 2 + s.memory 16 + 2) with
    pc := 25
    elapsed := s.elapsed + computeWidthWriteCost s
    halted := false }

theorem machineSteps_computeWidth_write (tail : Program) (oracle : Oracle) (s : MachineState) :
    machineSteps (computeWidthPrefix ++ tail) oracle 3 { s with pc := 22, halted := false } =
      some (computeWidthWritten s) := by
  simp [machineSteps, machineStep, computeWidthPrefix, computeWidthWritten, computeWidthWriteCost,
    MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

def computeWidthRestoreCost (s : MachineState) : ℕ :=
  74 + wordLength (s.memory 16) + wordLength (s.memory 17) +
    wordLength (s.memory 18) + wordLength (s.memory 19)

def computeWidthRestored (s : MachineState) : MachineState :=
  { (((s.write 0 (s.memory 16)).write 1 (s.memory 17)).write 2 (s.memory 18)).write 3 (s.memory 19) with
    pc := 29
    elapsed := s.elapsed + computeWidthRestoreCost s
    halted := false }

theorem machineSteps_computeWidth_restore (tail : Program) (oracle : Oracle) (s : MachineState) :
    machineSteps (computeWidthPrefix ++ tail) oracle 4 { s with pc := 25, halted := false } =
      some (computeWidthRestored s) := by
  simp [machineSteps, machineStep, computeWidthPrefix, computeWidthRestored, computeWidthRestoreCost,
    MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

theorem machineSteps_computeWidth_finish (tail : Program) (oracle : Oracle) (s : MachineState) :
    machineSteps (computeWidthPrefix ++ tail) oracle 7 { s with pc := 22, halted := false } =
      some (computeWidthRestored (computeWidthWritten s)) := by
  rw [show 7 = 3 + 4 from rfl, machineSteps_add, machineSteps_computeWidth_write, Option.bind_some]
  exact machineSteps_computeWidth_restore tail oracle (computeWidthWritten s)

/-- The caller's proved control fields permit an existing state to enter a block unchanged. -/
theorem computeWidth_control_eq (s : MachineState) (pc : ℕ)
    (hp : s.pc = pc) (hh : s.halted = false) : { s with pc := pc, halted := false } = s := by
  cases s
  simp_all

end Autoformalization.ReLUQuadrature
