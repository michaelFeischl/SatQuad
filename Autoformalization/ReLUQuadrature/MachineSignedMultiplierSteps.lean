module

public import Autoformalization.ReLUQuadrature.MachineConstantMultiplier
public import Autoformalization.ReLUQuadrature.MachineNegateWord
public import Autoformalization.ReLUQuadrature.SignedMultiplierRecords
public import Autoformalization.ReLUQuadrature.CoefficientWorkBounds

/-! Fixed signed coefficient compiler: actual parameter loads, conditional negation and output pointer. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def signedMultiplierInit : Program := [.literal 22 1,.add 18 1 22,.load 18 18]
def signedMultiplierSign : Program := [.load 24 1,.branchZero 24 553]
def signedMultiplierPrepare : Program := [.copy 19 23,.copy 23 2,.copy 30 3,.add 31 3 20]
def signedMultiplierBeforeSign : Program := signedMultiplierInit++relocateProgram 3 unsignedMultiplierPrefix
def signedMultiplierBeforeNegate : Program :=
  signedMultiplierBeforeSign++signedMultiplierSign++signedMultiplierPrepare

def signedMultiplierPrefix : Program := signedMultiplierBeforeNegate++
  relocateProgram 286 negateMachinePrefix++[.copy 23 31]

theorem signedMultiplierBeforeSign_length : signedMultiplierBeforeSign.length=280 := by
  simp [signedMultiplierBeforeSign,signedMultiplierInit,unsignedMultiplierPrefix_length]
theorem signedMultiplierBeforeNegate_length : signedMultiplierBeforeNegate.length=286 := by
  simp [signedMultiplierBeforeNegate,signedMultiplierBeforeSign_length,signedMultiplierSign,signedMultiplierPrepare]
theorem signedMultiplierPrefix_length : signedMultiplierPrefix.length=553 := by
  simp [signedMultiplierPrefix,signedMultiplierBeforeNegate_length,negateMachinePrefix_length]

def signedMultiplierInitCost (s : MachineState) : ℕ :=
  42+wordLength (s.memory 1)+wordLength (s.memory 1+1)+wordLength (s.memory (s.memory 1+1))
def signedMultiplierInitResult (s : MachineState) : MachineState :=
  { (s.write 22 1).write 18 (s.memory (s.memory 1+1)) with
    pc:=3,elapsed:=s.elapsed+signedMultiplierInitCost s }

theorem machineSteps_signedMultiplier_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hP : 32 ≤ s.memory 1) :
    machineSteps (signedMultiplierInit++tail) o 3 s=some (signedMultiplierInitResult s) := by
  simp [signedMultiplierInit,signedMultiplierInitResult,signedMultiplierInitCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    show s.memory 1+1≠18 by omega,show s.memory 1+1≠22 by omega]
  constructor
  · funext i
    by_cases h18 : i=18 <;> by_cases h22 : i=22 <;> simp_all
  · omega

def signedMultiplierSignCost (s : MachineState) : ℕ :=
  60+wordLength (s.memory 1)+2*wordLength (s.memory (s.memory 1))
def signedMultiplierSignResult (s : MachineState) : MachineState :=
  {s.write 24 (s.memory (s.memory 1)) with
    pc:=if s.memory (s.memory 1)=0 then 553 else 282
    elapsed:=s.elapsed+signedMultiplierSignCost s }

theorem machineSteps_signedMultiplier_sign (pre tail : Program) (hlen : pre.length=280)
    (o : Oracle) (s : MachineState) (hp : s.pc=280) (hh : s.halted=false) :
    machineSteps (pre++signedMultiplierSign++tail) o 2 s=some (signedMultiplierSignResult s) := by
  simp [signedMultiplierSign,signedMultiplierSignResult,signedMultiplierSignCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

def signedMultiplierPrepareCost (s : MachineState) : ℕ :=
  116+wordLength (s.memory 23)+wordLength (s.memory 2)+2*wordLength (s.memory 3)+wordLength (s.memory 20)
def signedMultiplierPrepareResult (s : MachineState) : MachineState :=
  { (((s.write 19 (s.memory 23)).write 23 (s.memory 2)).write 30 (s.memory 3)).write
    31 (s.memory 3+s.memory 20) with
    pc:=286,elapsed:=s.elapsed+signedMultiplierPrepareCost s }

theorem machineSteps_signedMultiplier_prepare (pre tail : Program) (hlen : pre.length=282)
    (o : Oracle) (s : MachineState) (hp : s.pc=282) (hh : s.halted=false) :
    machineSteps (pre++signedMultiplierPrepare++tail) o 4 s=some (signedMultiplierPrepareResult s) := by
  simp [signedMultiplierPrepare,signedMultiplierPrepareResult,signedMultiplierPrepareCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

def signedMultiplierFinishResult (s : MachineState) : MachineState :=
  {s.write 23 (s.memory 31) with pc:=553,elapsed:=s.elapsed+32+wordLength (s.memory 31)}

theorem machineSteps_signedMultiplier_finish (pre tail : Program) (hlen : pre.length=552)
    (o : Oracle) (s : MachineState) (hp : s.pc=552) (hh : s.halted=false) :
    machineSteps (pre++[.copy 23 31]++tail) o 1 s=some (signedMultiplierFinishResult s) := by
  simp [signedMultiplierFinishResult,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,hlen]
  omega

end Autoformalization.ReLUQuadrature
