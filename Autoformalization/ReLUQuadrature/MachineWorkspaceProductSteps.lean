module

public import Autoformalization.ReLUQuadrature.MachineProduct

/-! Real header-preserving preparation of the compiler's width-times-bitwidth allocation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def workspaceProductSetup : Program :=
  [.copy 24 0,.copy 25 1,.copy 26 2,.copy 27 3,.copy 0 14,.copy 1 20]
def workspaceProductFinish : Program :=
  [.copy 19 2,.copy 0 24,.copy 1 25,.copy 2 26,.copy 3 27]
def workspaceProductBeforeFinish : Program := workspaceProductSetup++relocateProgram 6 productPrefix
def workspaceProductPrefix : Program := workspaceProductBeforeFinish++workspaceProductFinish

theorem workspaceProductBeforeFinish_length : workspaceProductBeforeFinish.length=15 := by decide
theorem workspaceProductPrefix_length : workspaceProductPrefix.length=20 := by decide

def workspaceProductSetupCost (s : MachineState) : ℕ :=
  75+wordLength (s.memory 0)+wordLength (s.memory 1)+wordLength (s.memory 2)+
    wordLength (s.memory 3)+wordLength (s.memory 14)+wordLength (s.memory 20)
def workspaceProductSetupResult (s : MachineState) : MachineState :=
  { (((((s.write 24 (s.memory 0)).write 25 (s.memory 1)).write 26 (s.memory 2)).write
      27 (s.memory 3)).write 0 (s.memory 14)).write 1 (s.memory 20) with
    pc:=6,elapsed:=s.elapsed+workspaceProductSetupCost s }

theorem machineSteps_workspaceProduct_setup (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (workspaceProductPrefix++tail) o 6 s=some (workspaceProductSetupResult s) := by
  simp [workspaceProductPrefix,workspaceProductBeforeFinish,workspaceProductSetup,
    workspaceProductSetupResult,workspaceProductSetupCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def workspaceProductFinishCost (s : MachineState) : ℕ :=
  92+wordLength (s.memory 2)+wordLength (s.memory 24)+wordLength (s.memory 25)+
    wordLength (s.memory 26)+wordLength (s.memory 27)
def workspaceProductFinishResult (s : MachineState) : MachineState :=
  { ((((s.write 19 (s.memory 2)).write 0 (s.memory 24)).write 1 (s.memory 25)).write
      2 (s.memory 26)).write 3 (s.memory 27) with
    pc:=20,elapsed:=s.elapsed+workspaceProductFinishCost s }

theorem machineSteps_workspaceProduct_finish (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=15) (hh : s.halted=false) :
    machineSteps (workspaceProductPrefix++tail) o 5 s=some (workspaceProductFinishResult s) := by
  simp [workspaceProductPrefix,workspaceProductBeforeFinish,workspaceProductSetup,productPrefix,
    productSetup,multiplyPrefix,workspaceProductFinish,relocateProgram,Instruction.relocate,
    workspaceProductFinishResult,workspaceProductFinishCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

end Autoformalization.ReLUQuadrature
