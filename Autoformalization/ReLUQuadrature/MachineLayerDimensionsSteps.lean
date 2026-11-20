module

public import Autoformalization.ReLUQuadrature.MachineProduct

/-! Actual canonical layer-header loads and pointer arithmetic around the fixed multiplication block. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def layerDimensionsSetup : Program :=
  [.copy 16 0,.literal 17 1,.load 9 15,.add 18 15 17,.load 10 18,
   .add 18 18 17,.load 11 18,.add 13 18 17,.copy 0 10,.copy 1 11]
def layerDimensionsFinish : Program :=
  [.add 19 2 2,.add 14 13 19,.add 19 11 11,.add 15 14 19,.copy 0 16]
def layerDimensionsBeforeFinish : Program := layerDimensionsSetup++relocateProgram 10 productPrefix
def layerDimensionsPrefix : Program := layerDimensionsBeforeFinish++layerDimensionsFinish

theorem layerDimensionsBeforeFinish_length : layerDimensionsBeforeFinish.length=19 := by decide
theorem layerDimensionsPrefix_length : layerDimensionsPrefix.length=24 := by decide

def layerDimensionsSetupCost (s : MachineState) (P tag n m : ℕ) : ℕ :=
  166+wordLength (s.memory 0)+2*wordLength P+2*wordLength (P+1)+2*wordLength (P+2)+
    wordLength tag+2*wordLength n+2*wordLength m

def layerDimensionsSetupResult (s : MachineState) (P tag n m : ℕ) : MachineState :=
  { (((((((((s.write 16 (s.memory 0)).write 17 1).write 9 tag).write 18 (P+1)).write 10 n).write
      18 (P+2)).write 11 m).write 13 (P+3)).write 0 n).write 1 m with
    pc:=10,elapsed:=s.elapsed+layerDimensionsSetupCost s P tag n m }

private def layerDimensionsLoadTagResult (s : MachineState) (P tag : ℕ) : MachineState :=
  { ((s.write 16 (s.memory 0)).write 17 1).write 9 tag with
    pc:=3
    elapsed:=s.elapsed+34+wordLength (s.memory 0)+wordLength P+wordLength tag }

private theorem machineSteps_layerDimensions_tag (tail : Program) (o : Oracle) (s : MachineState)
    (P tag : ℕ) (hp : s.pc=0) (hh : s.halted=false) (h15 : s.memory 15=P)
    (hP : 32≤P) (htag : s.memory P=tag) :
    machineSteps (layerDimensionsPrefix++tail) o 3 s=some (layerDimensionsLoadTagResult s P tag) := by
  simp [layerDimensionsPrefix,layerDimensionsBeforeFinish,layerDimensionsSetup,
    layerDimensionsLoadTagResult,machineSteps,machineStep,hp,hh,h15,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,show P≠16 by omega,show P≠17 by omega,htag]
  omega

private def layerDimensionsLoadWidthsResult (s : MachineState) (P n m : ℕ) : MachineState :=
  { ((((s.write 18 (P+1)).write 10 n).write 18 (P+2)).write 11 m).write 13 (P+3) with
    pc:=8
    elapsed:=s.elapsed+102+wordLength P+2*wordLength (P+1)+2*wordLength (P+2)+wordLength n+wordLength m }

private theorem machineSteps_layerDimensions_widths (tail : Program) (o : Oracle) (s : MachineState)
    (P n m : ℕ) (hp : s.pc=3) (hh : s.halted=false) (h15 : s.memory 15=P)
    (h17 : s.memory 17=1) (hP : 32≤P) (hn : s.memory (P+1)=n) (hm : s.memory (P+2)=m) :
    machineSteps (layerDimensionsPrefix++tail) o 5 s=some (layerDimensionsLoadWidthsResult s P n m) := by
  simp [layerDimensionsPrefix,layerDimensionsBeforeFinish,layerDimensionsSetup,
    layerDimensionsLoadWidthsResult,machineSteps,machineStep,hp,hh,h15,h17,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,show P+1≠18 by omega,
    show P+2≠18 by omega,show P+2≠10 by omega,hn,hm]
  rw [show P+1+1=P+2 by omega]
  omega

private def layerDimensionsLoadCopiesResult (s : MachineState) : MachineState :=
  { (s.write 0 (s.memory 10)).write 1 (s.memory 11) with
    pc:=10
    elapsed:=s.elapsed+30+wordLength (s.memory 10)+wordLength (s.memory 11) }

private theorem machineSteps_layerDimensions_copies (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=8) (hh : s.halted=false) :
    machineSteps (layerDimensionsPrefix++tail) o 2 s=some (layerDimensionsLoadCopiesResult s) := by
  simp [layerDimensionsPrefix,layerDimensionsBeforeFinish,layerDimensionsSetup,
    layerDimensionsLoadCopiesResult,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  omega

theorem machineSteps_layerDimensions_setup (tail : Program) (o : Oracle) (s : MachineState)
    (P tag n m : ℕ) (hp : s.pc=0) (hh : s.halted=false) (h15 : s.memory 15=P)
    (hP : 32≤P) (htag : s.memory P=tag) (hn : s.memory (P+1)=n) (hm : s.memory (P+2)=m) :
    machineSteps (layerDimensionsPrefix++tail) o 10 s=some (layerDimensionsSetupResult s P tag n m) := by
  let t := layerDimensionsLoadTagResult s P tag
  have h15t : t.memory 15=P := by simp [t,layerDimensionsLoadTagResult,MachineState.write,h15]
  have h17t : t.memory 17=1 := rfl
  have hnt : t.memory (P+1)=n := by
    simpa [t,layerDimensionsLoadTagResult,MachineState.write,show P+1≠9 by omega,
      show P+1≠17 by omega,show P+1≠16 by omega] using hn
  have hmt : t.memory (P+2)=m := by
    simpa [t,layerDimensionsLoadTagResult,MachineState.write,show P+2≠9 by omega,
      show P+2≠17 by omega,show P+2≠16 by omega] using hm
  have hw := machineSteps_layerDimensions_widths tail o t P n m rfl hh h15t h17t hP hnt hmt
  rw [show 10=3+(5+2) from rfl,machineSteps_add,
    machineSteps_layerDimensions_tag tail o s P tag hp hh h15 hP htag,Option.bind_some,
    machineSteps_add,hw,Option.bind_some,machineSteps_layerDimensions_copies tail o (layerDimensionsLoadWidthsResult t P n m) rfl hh]
  have hc0 : (layerDimensionsLoadWidthsResult t P n m).memory 10=n := rfl
  have hc1 : (layerDimensionsLoadWidthsResult t P n m).memory 11=m := rfl
  simp only [layerDimensionsLoadCopiesResult]
  rw [hc0,hc1]
  simp only [layerDimensionsLoadWidthsResult,t,layerDimensionsLoadTagResult,
    layerDimensionsSetupResult,layerDimensionsSetupCost]
  congr 2
  omega

def layerDimensionsFinishCost (s : MachineState) : ℕ :=
  114+2*wordLength (s.memory 2)+wordLength (s.memory 13)+wordLength (2*s.memory 2)+
    2*wordLength (s.memory 11)+wordLength (s.memory 13+2*s.memory 2)+
    wordLength (2*s.memory 11)+wordLength (s.memory 16)

def layerDimensionsFinishResult (s : MachineState) : MachineState :=
  { ((((s.write 19 (2*s.memory 2)).write 14 (s.memory 13+2*s.memory 2)).write
      19 (2*s.memory 11)).write 15 (s.memory 13+2*s.memory 2+2*s.memory 11)).write 0 (s.memory 16) with
    pc:=24,elapsed:=s.elapsed+layerDimensionsFinishCost s }

theorem machineSteps_layerDimensions_finish (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=19) (hh : s.halted=false) :
    machineSteps (layerDimensionsPrefix++tail) o 5 s=some (layerDimensionsFinishResult s) := by
  simp [layerDimensionsPrefix,layerDimensionsBeforeFinish,layerDimensionsSetup,productPrefix,
    productSetup,multiplyPrefix,layerDimensionsFinish,relocateProgram,Instruction.relocate,
    layerDimensionsFinishResult,layerDimensionsFinishCost,machineSteps,machineStep,hp,hh,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,two_mul]
  omega

end Autoformalization.ReLUQuadrature
