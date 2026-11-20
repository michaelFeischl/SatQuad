module

public import Autoformalization.ReLUQuadrature.MachineHeader
public import Autoformalization.ReLUQuadrature.NetworkRecords

/-! Fixed instruction syntax for consuming the actual tagged network input records.
This module proves initialization only; complete parsing semantics is a separate obligation. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Fixed parser code: both signed-store loops are inlined; cells0..3 retain the problem header.
Heap begins at32. Cells9..14 track row count, layer tag, widths, depth and maximum width. -/
def networkParserPrefix : Program :=
  [.literal 8 1, .literal 5 32, .literal 13 0, .literal 14 1,
   .readInput 10 45, .branchZero 10 7, .readNatInput 15,
   .readNatInput 11, .readNatInput 12,
   .store 5 10, .add 5 5 8, .store 5 11, .add 5 5 8, .store 5 12, .add 5 5 8,
   .readNatInput 9,
   .branchZero 9 29, .readNatInput 4,
   .branchZero 4 27, .readInput 6 27, .readNatInput 7, .store 5 6,
   .add 5 5 8, .store 5 7, .add 5 5 8, .sub 4 4 8, .jump 18,
   .sub 9 9 8, .jump 16,
   .readNatInput 4,
   .branchZero 4 39, .readInput 6 39, .readNatInput 7, .store 5 6,
   .add 5 5 8, .store 5 7, .add 5 5 8, .sub 4 4 8, .jump 30,
   .add 13 13 8, .sub 15 12 14, .branchZero 15 43, .copy 14 12,
   .branchZero 10 45, .jump 4]

theorem networkParserPrefix_length : networkParserPrefix.length = 45 := rfl

def networkParserInputState (frame : MachineState) : MachineState :=
  { frame with pc := 0, halted := false }

def networkParserInitializedState (frame : MachineState) : MachineState :=
  { frame with
    pc := 4
    memory := fun a => if a = 14 then 1 else if a = 13 then 0 else
      if a = 5 then 32 else if a = 8 then 1 else frame.memory a
    elapsed := frame.elapsed+51
    halted := false }

/-- Actual initialization has constant cost and preserves all input, output and oracle buffers. -/
theorem machineSteps_networkParser_initialize (tail : Program) (oracle : Oracle) (frame : MachineState) :
    machineSteps (networkParserPrefix ++ tail) oracle 4 (networkParserInputState frame) =
      some (networkParserInitializedState frame) := by
  simp [machineSteps, machineStep, networkParserPrefix, networkParserInputState,
    networkParserInitializedState, MachineState.write, instructionCost, Instruction.immediates,
    wordLength]

end Autoformalization.ReLUQuadrature
