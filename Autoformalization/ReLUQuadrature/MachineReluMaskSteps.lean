module

public import Autoformalization.ReLUQuadrature.MachineAndLoop
public import Autoformalization.ReLUQuadrature.MachineFill

/-! Literal preparation blocks for the actual sign-mask ReLU gate generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def reluMaskSetup : Program :=
  [.branchZero 6 48, .copy 16 4, .copy 17 5, .copy 18 6, .copy 19 7, .copy 21 8,
   .literal 14 1, .literal 9 1, .load 10 4, .literal 11 0]
def reluMaskFillSetup : Program := [.copy 4 18, .copy 5 19, .copy 6 21]
def reluMaskAndSetup : Program := [.copy 4 16, .copy 5 17, .copy 6 18, .copy 7 19]
def reluMaskBeforeFill : Program := reluMaskSetup ++ relocateProgram 10 appendGatePrefix ++ reluMaskFillSetup
def reluMaskBeforeAnd : Program := reluMaskBeforeFill ++ relocateProgram 20 fillPrefix ++ reluMaskAndSetup
def reluMaskPrefix : Program := reluMaskBeforeAnd ++ relocateProgram 30 andMachinePrefix

theorem reluMaskBeforeFill_length : reluMaskBeforeFill.length = 20 := by decide
theorem reluMaskBeforeAnd_length : reluMaskBeforeAnd.length = 30 := by decide
theorem reluMaskPrefix_length : reluMaskPrefix.length = 48 := by decide

def reluMaskSetupCost (s : MachineState) : ℕ :=
  146+2*wordLength (s.memory 6)+2*wordLength (s.memory 4)+wordLength (s.memory 5)+
    wordLength (s.memory 7)+wordLength (s.memory 8)+wordLength (s.memory (s.memory 4))
def reluMaskSaveResult (s : MachineState) : MachineState :=
  { ((((s.write 16 (s.memory 4)).write 17 (s.memory 5)).write 18 (s.memory 6)).write 19
    (s.memory 7)).write 21 (s.memory 8) with
    pc := 6
    elapsed := s.elapsed+88+2*wordLength (s.memory 6)+wordLength (s.memory 4)+
      wordLength (s.memory 5)+wordLength (s.memory 7)+wordLength (s.memory 8) }
def reluMaskSignResult (s : MachineState) : MachineState :=
  { (((s.write 14 1).write 9 1).write 10 (s.memory (s.memory 4))).write 11 0 with
    pc := 10
    elapsed := s.elapsed+58+wordLength (s.memory 4)+wordLength (s.memory (s.memory 4)) }
def reluMaskSetupResult (s : MachineState) : MachineState := reluMaskSignResult (reluMaskSaveResult s)

theorem machineSteps_reluMask_zero (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hz : s.memory 6=0) :
    machineSteps (reluMaskPrefix++tail) oracle 1 s =
      some {s with pc := 48, elapsed := s.elapsed+14} := by
  simp [reluMaskPrefix,reluMaskBeforeAnd,reluMaskBeforeFill,reluMaskSetup,machineSteps,machineStep,
    hp,hh,hz,instructionCost,Instruction.immediates,wordLength]

theorem machineSteps_reluMask_save (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hz : s.memory 6≠0) :
    machineSteps (reluMaskPrefix++tail) oracle 6 s = some (reluMaskSaveResult s) := by
  simp [reluMaskPrefix,reluMaskBeforeAnd,reluMaskBeforeFill,reluMaskSetup,
    reluMaskSaveResult,machineSteps,machineStep,hp,hh,hz,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  omega

theorem machineSteps_reluMask_sign (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=6) (hh : s.halted=false) (hL : 32≤s.memory 4) :
    machineSteps (reluMaskPrefix++tail) oracle 4 s = some (reluMaskSignResult s) := by
  simp [reluMaskPrefix,reluMaskBeforeAnd,reluMaskBeforeFill,reluMaskSetup,
    reluMaskSignResult,machineSteps,machineStep,hp,hh,MachineState.write,
    show s.memory 4≠14 by omega,show s.memory 4≠9 by omega,
    instructionCost,Instruction.immediates,wordLength]
  omega

theorem machineSteps_reluMask_setup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hz : s.memory 6≠0) (hL : 32≤s.memory 4) :
    machineSteps (reluMaskPrefix++tail) oracle 10 s = some (reluMaskSetupResult s) := by
  rw [show 10=6+4 from rfl,machineSteps_add,machineSteps_reluMask_save _ _ _ hp hh hz,Option.bind_some]
  exact machineSteps_reluMask_sign tail oracle (reluMaskSaveResult s) rfl hh
    (by simpa [reluMaskSaveResult,MachineState.write] using hL)

def reluMaskFillSetupCost (s : MachineState) : ℕ :=
  60+wordLength (s.memory 18)+wordLength (s.memory 19)+wordLength (s.memory 21)
def reluMaskFillSetupResult (s : MachineState) : MachineState :=
  { ((s.write 4 (s.memory 18)).write 5 (s.memory 19)).write 6 (s.memory 21) with
    pc := 20, elapsed := s.elapsed+reluMaskFillSetupCost s }

theorem machineSteps_reluMask_fillSetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=17) (hh : s.halted=false) :
    machineSteps (reluMaskPrefix++tail) oracle 3 s = some (reluMaskFillSetupResult s) := by
  simp [reluMaskPrefix,reluMaskBeforeAnd,reluMaskBeforeFill,reluMaskSetup,reluMaskFillSetup,
    appendGatePrefix,relocateProgram,Instruction.relocate,reluMaskFillSetupResult,reluMaskFillSetupCost,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def reluMaskAndSetupCost (s : MachineState) : ℕ :=
  80+wordLength (s.memory 16)+wordLength (s.memory 17)+wordLength (s.memory 18)+wordLength (s.memory 19)
def reluMaskAndSetupResult (s : MachineState) : MachineState :=
  { (((s.write 4 (s.memory 16)).write 5 (s.memory 17)).write 6 (s.memory 18)).write 7 (s.memory 19) with
    pc := 30, elapsed := s.elapsed+reluMaskAndSetupCost s }

theorem machineSteps_reluMask_andSetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=26) (hh : s.halted=false) :
    machineSteps (reluMaskPrefix++tail) oracle 4 s = some (reluMaskAndSetupResult s) := by
  simp [reluMaskPrefix,reluMaskBeforeAnd,reluMaskBeforeFill,reluMaskSetup,reluMaskFillSetup,
    reluMaskAndSetup,appendGatePrefix,fillPrefix,relocateProgram,Instruction.relocate,
    reluMaskAndSetupResult,reluMaskAndSetupCost,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  omega

end Autoformalization.ReLUQuadrature
