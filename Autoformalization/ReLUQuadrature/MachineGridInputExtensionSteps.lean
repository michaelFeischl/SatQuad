module

public import Autoformalization.ReLUQuadrature.MachineAppendGate
public import Autoformalization.ReLUQuadrature.MachineBlockExecution
public import Autoformalization.ReLUQuadrature.MachineRangeFill

/-! Literal fixed instruction blocks for constructing the source grid-input extension wire table. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def gridInputExtensionSetup : Program := [.copy 17 8,.copy 16 5,.literal 14 1,.literal 9 0,.literal 10 0,.literal 11 0]
def gridInputExtensionFillSetup : Program := [.sub 4 20 0,.copy 5 16,.copy 6 17]
def gridInputExtensionRangeSetup : Program := [.copy 4 0,.literal 6 0]
def gridInputExtensionBeforeFill : Program := gridInputExtensionSetup++relocateProgram 6 appendGatePrefix++gridInputExtensionFillSetup
def gridInputExtensionBeforeRange : Program := gridInputExtensionBeforeFill++relocateProgram 16 fillPrefix++gridInputExtensionRangeSetup
def gridInputExtensionPrefix : Program := gridInputExtensionBeforeRange++relocateProgram 24 rangeFillPrefix

theorem gridInputExtensionBeforeFill_length : gridInputExtensionBeforeFill.length=16 := by decide
theorem gridInputExtensionBeforeRange_length : gridInputExtensionBeforeRange.length=24 := by decide
theorem gridInputExtensionPrefix_length : gridInputExtensionPrefix.length=31 := by decide

def gridInputExtensionSetupResult (s : MachineState) : MachineState :=
  { (((((s.write 17 (s.memory 8)).write 16 (s.memory 5)).write 14 1).write 9 0).write 10 0).write 11 0 with
    pc:=6
    elapsed:=s.elapsed+75+wordLength (s.memory 8)+wordLength (s.memory 5) }

theorem machineSteps_gridInputExtension_setup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (gridInputExtensionPrefix++tail) oracle 6 s=some (gridInputExtensionSetupResult s) := by
  simp [gridInputExtensionPrefix,gridInputExtensionBeforeRange,gridInputExtensionBeforeFill,gridInputExtensionSetup,
    gridInputExtensionSetupResult,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  omega

def gridInputExtensionFillSetupCost (s : MachineState) : ℕ :=
  56+wordLength (s.memory 20)+wordLength (s.memory 0)+wordLength (s.memory 16)+wordLength (s.memory 17)
def gridInputExtensionFillSetupResult (s : MachineState) : MachineState :=
  { ((s.write 4 (s.memory 20-s.memory 0)).write 5 (s.memory 16)).write 6 (s.memory 17) with
    pc:=16
    elapsed:=s.elapsed+gridInputExtensionFillSetupCost s }

theorem machineSteps_gridInputExtension_fillSetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=13) (hh : s.halted=false) :
    machineSteps (gridInputExtensionPrefix++tail) oracle 3 s=some (gridInputExtensionFillSetupResult s) := by
  simp [gridInputExtensionPrefix,gridInputExtensionBeforeRange,gridInputExtensionBeforeFill,gridInputExtensionSetup,gridInputExtensionFillSetup,
    appendGatePrefix,relocateProgram,Instruction.relocate,gridInputExtensionFillSetupResult,gridInputExtensionFillSetupCost,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def gridInputExtensionRangeSetupResult (s : MachineState) : MachineState :=
  { (s.write 4 (s.memory 0)).write 6 0 with
    pc:=24
    elapsed:=s.elapsed+32+wordLength (s.memory 0) }

theorem machineSteps_gridInputExtension_rangeSetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=22) (hh : s.halted=false) :
    machineSteps (gridInputExtensionPrefix++tail) oracle 2 s=some (gridInputExtensionRangeSetupResult s) := by
  simp [gridInputExtensionPrefix,gridInputExtensionBeforeRange,gridInputExtensionBeforeFill,gridInputExtensionSetup,gridInputExtensionFillSetup,
    gridInputExtensionRangeSetup,appendGatePrefix,fillPrefix,relocateProgram,Instruction.relocate,
    gridInputExtensionRangeSetupResult,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  omega

end Autoformalization.ReLUQuadrature
