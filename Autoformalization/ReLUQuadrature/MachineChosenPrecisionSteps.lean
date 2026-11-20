module

public import Autoformalization.ReLUQuadrature.PrecisionResourceBounds
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Literal setup and final additions for the source's prescribed precision. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def chosenPrecisionSetup : Program := [.literal 6 1,.sub 4 21 6,.literal 5 0]
def chosenPrecisionFinish : Program := [.add 0 1 6,.add 0 0 5]
def chosenPrecisionPrefix : Program :=
  chosenPrecisionSetup++relocateProgram 3 bitLengthInstructions++chosenPrecisionFinish

theorem chosenPrecisionPrefix_length : chosenPrecisionPrefix.length=9 := rfl

def chosenPrecisionSetupResult (s : MachineState) : MachineState :=
  { ((s.write 6 1).write 4 (s.memory 21-1)).write 5 0 with
    pc:=3
    elapsed:=s.elapsed+35+wordLength (s.memory 21) }

theorem machineSteps_chosenPrecisionSetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (chosenPrecisionPrefix++tail) oracle 3 s=some (chosenPrecisionSetupResult s) := by
  simp [chosenPrecisionPrefix,chosenPrecisionSetup,chosenPrecisionSetupResult,machineSteps,machineStep,
    hp,hh,instructionCost,Instruction.immediates,wordLength,MachineState.write]
  omega

def chosenPrecisionFinishResult (s : MachineState) : MachineState :=
  { s.write 0 (s.memory 1+1+s.memory 5) with
    pc:=9
    elapsed:=s.elapsed+30+wordLength (s.memory 1)+wordLength (s.memory 1+1)+wordLength (s.memory 5) }

theorem machineSteps_chosenPrecisionFinish (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=7) (hh : s.halted=false) (hone : s.memory 6=1) :
    machineSteps (chosenPrecisionPrefix++tail) oracle 2 s=some (chosenPrecisionFinishResult s) := by
  simp [chosenPrecisionPrefix,chosenPrecisionSetup,chosenPrecisionFinish,bitLengthInstructions,
    relocateProgram,Instruction.relocate,chosenPrecisionFinishResult,machineSteps,machineStep,
    hp,hh,hone,instructionCost,Instruction.immediates,wordLength,MachineState.write]
  constructor
  · funext a
    by_cases h0 : a=0 <;> simp_all
  · omega

end Autoformalization.ReLUQuadrature
