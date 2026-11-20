module

public import Autoformalization.ReLUQuadrature.MachineGridInputExtension

/-! Actual transition from generated grid references to the first canonical network layer. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def gridLaunchFinish : Program := [.copy 17 0,.copy 0 31,.literal 15 32]
def gridLaunchPrefix : Program := gridInputExtensionPrefix++gridLaunchFinish

theorem gridLaunchPrefix_length : gridLaunchPrefix.length=34 := by
  simp [gridLaunchPrefix,gridInputExtensionPrefix_length,gridLaunchFinish]

def gridLaunchFinishResult (s : MachineState) : MachineState :=
  {((s.write 17 (s.memory 0)).write 0 (s.memory 31)).write 15 32 with
    pc:=34,elapsed:=s.elapsed+68+wordLength (s.memory 0)+wordLength (s.memory 31)}

theorem machineSteps_gridLaunch_finish (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=31) (hh : s.halted=false) :
    machineSteps (gridLaunchPrefix++tail) o 3 s=some (gridLaunchFinishResult s) := by
  simp [gridLaunchPrefix,gridLaunchFinish,gridInputExtensionPrefix_length,gridLaunchFinishResult,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    List.getElem?_append]
  omega

def gridLaunchScratch : List ℕ := [0,15]++gridInputExtensionScratch

theorem not_mem_gridLaunchScratch (a : ℕ) (ha : 32 ≤ a) : a∉gridLaunchScratch := by
  simp only [gridLaunchScratch,gridInputExtensionScratch,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

end Autoformalization.ReLUQuadrature
