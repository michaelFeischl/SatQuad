module

public import Autoformalization.ReLUQuadrature.MachineAddWords
public import Autoformalization.ReLUQuadrature.MachineFill
public import Autoformalization.ReLUQuadrature.SumGateRecords

/-! Literal control blocks for the source tail-first finite-word sum generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def sumWordsZeroInitInstructions : Program :=
  [.literal 14 1,.literal 9 0,.literal 10 0,.literal 11 0,.copy 6 8,.copy 4 20,.copy 5 23]
def sumWordsZeroPrefix : Program :=
  sumWordsZeroInitInstructions++relocateProgram 7 appendGatePrefix++relocateProgram 14 fillPrefix

def sumWordsHeaderInstructions : Program :=
  [.branchZero 20 248,.copy 13 18,.copy 15 19,.literal 22 1,.branchZero 13 8,
   .add 15 15 20,.sub 13 13 22,.jump 4,.copy 13 18]
def sumWordsPrepareInstructions : Program :=
  [.branchZero 13 250,.copy 4 15,.add 5 23 20,.add 6 31 20,.copy 7 20]
def sumWordsFooterInstructions : Program :=
  [.sub 15 15 20,.literal 22 1,.sub 13 13 22,.copy 16 23,.copy 23 31,.copy 31 16,.jump 29]
def sumWordsEmptyInstructions : Program := [.literal 13 0,.copy 15 19]
def sumWordsMachinePrefix : Program :=
  sumWordsHeaderInstructions++relocateProgram 9 sumWordsZeroPrefix++sumWordsPrepareInstructions++
    relocateProgram 34 addWordsMachinePrefix++sumWordsFooterInstructions++sumWordsEmptyInstructions

theorem sumWordsZeroPrefix_length : sumWordsZeroPrefix.length=20 := by decide

theorem sumWordsMachinePrefix_length : sumWordsMachinePrefix.length=250 := by
  simp [sumWordsMachinePrefix,sumWordsHeaderInstructions,sumWordsZeroPrefix_length,
    sumWordsPrepareInstructions,addWordsMachinePrefix_length,sumWordsFooterInstructions,sumWordsEmptyInstructions]

def sumWordsZeroInitCost (s : MachineState) : ℕ :=
  89+wordLength (s.memory 8)+wordLength (s.memory 20)+wordLength (s.memory 23)
def sumWordsZeroInitResult (s : MachineState) : MachineState :=
  { ((((((s.write 14 1).write 9 0).write 10 0).write 11 0).write 6 (s.memory 8)).write
      4 (s.memory 20)).write 5 (s.memory 23) with pc:=7,elapsed:=s.elapsed+sumWordsZeroInitCost s }

theorem machineSteps_sumWords_zero_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (sumWordsZeroPrefix++tail) o 7 s=some (sumWordsZeroInitResult s) := by
  simp [sumWordsZeroPrefix,sumWordsZeroInitInstructions,sumWordsZeroInitCost,sumWordsZeroInitResult,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

theorem machineSteps_sumWords_width_pos (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hB : s.memory 20≠0) :
    machineSteps (sumWordsMachinePrefix++tail) o 1 s=
      some {s with pc:=1,elapsed:=s.elapsed+17+wordLength (s.memory 20)} := by
  simp [sumWordsMachinePrefix,sumWordsHeaderInstructions,machineSteps,machineStep,hp,hh,hB,
    instructionCost,Instruction.immediates,wordLength]
  omega

def sumWordsPointerInitResult (s : MachineState) : MachineState :=
  {((s.write 13 (s.memory 18)).write 15 (s.memory 19)).write 22 1 with
    pc:=4,elapsed:=s.elapsed+42+wordLength (s.memory 18)+wordLength (s.memory 19)}

theorem machineSteps_sumWords_pointer_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=1) (hh : s.halted=false) :
    machineSteps (sumWordsMachinePrefix++tail) o 3 s=some (sumWordsPointerInitResult s) := by
  simp [sumWordsMachinePrefix,sumWordsHeaderInstructions,sumWordsPointerInitResult,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def sumWordsPointerIterationCost (s : MachineState) : ℕ :=
  71+2*wordLength (s.memory 13)+wordLength (s.memory 15)+wordLength (s.memory 20)
def sumWordsPointerIterationResult (s : MachineState) : MachineState :=
  {(s.write 15 (s.memory 15+s.memory 20)).write 13 (s.memory 13-1) with
    pc:=4,elapsed:=s.elapsed+sumWordsPointerIterationCost s}

theorem machineSteps_sumWords_pointer_iteration (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=4) (hh : s.halted=false) (hc : s.memory 13≠0) (hone : s.memory 22=1) :
    machineSteps (sumWordsMachinePrefix++tail) o 4 s=some (sumWordsPointerIterationResult s) := by
  simp [sumWordsMachinePrefix,sumWordsHeaderInstructions,sumWordsPointerIterationCost,sumWordsPointerIterationResult,
    machineSteps,machineStep,hp,hh,hc,hone,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def sumWordsPointerFinishResult (s : MachineState) : MachineState :=
  {s.write 13 (s.memory 18) with pc:=9,elapsed:=s.elapsed+36+wordLength (s.memory 18)}

theorem machineSteps_sumWords_pointer_finish (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=4) (hh : s.halted=false) (hz : s.memory 13=0) :
    machineSteps (sumWordsMachinePrefix++tail) o 2 s=some (sumWordsPointerFinishResult s) := by
  simp [sumWordsMachinePrefix,sumWordsHeaderInstructions,sumWordsPointerFinishResult,machineSteps,machineStep,
    hp,hh,hz,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def sumWordsPrepareCost (s : MachineState) : ℕ :=
  118+wordLength (s.memory 13)+wordLength (s.memory 15)+wordLength (s.memory 23)+
    wordLength (s.memory 31)+3*wordLength (s.memory 20)
def sumWordsPrepareResult (s : MachineState) : MachineState :=
  {(((s.write 4 (s.memory 15)).write 5 (s.memory 23+s.memory 20)).write
    6 (s.memory 31+s.memory 20)).write 7 (s.memory 20) with
      pc:=34,elapsed:=s.elapsed+sumWordsPrepareCost s}

theorem machineSteps_sumWords_prepare (pre tail : Program) (hlen : pre.length=29)
    (o : Oracle) (s : MachineState) (hp : s.pc=29) (hh : s.halted=false) (hc : s.memory 13≠0) :
    machineSteps (pre++sumWordsPrepareInstructions++tail) o 5 s=some (sumWordsPrepareResult s) := by
  simp [sumWordsPrepareInstructions,sumWordsPrepareResult,sumWordsPrepareCost,machineSteps,machineStep,
    hp,hh,hc,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

theorem machineSteps_sumWords_exit (pre tail : Program) (hlen : pre.length=29)
    (o : Oracle) (s : MachineState) (hp : s.pc=29) (hh : s.halted=false) (hz : s.memory 13=0) :
    machineSteps (pre++sumWordsPrepareInstructions++tail) o 1 s=
      some {s with pc:=250,elapsed:=s.elapsed+25} := by
  simp [sumWordsPrepareInstructions,machineSteps,machineStep,hp,hh,hz,
    instructionCost,Instruction.immediates,wordLength,hlen]

def sumWordsFooterCost (s : MachineState) : ℕ :=
  194+wordLength (s.memory 15)+wordLength (s.memory 20)+wordLength (s.memory 13)+
    2*wordLength (s.memory 23)+wordLength (s.memory 31)
def sumWordsFooterResult (s : MachineState) : MachineState :=
  {(((((s.write 15 (s.memory 15-s.memory 20)).write 22 1).write 13 (s.memory 13-1)).write
    16 (s.memory 23)).write 23 (s.memory 31)).write 31 (s.memory 23) with
      pc:=29,elapsed:=s.elapsed+sumWordsFooterCost s}

theorem machineSteps_sumWords_footer (pre tail : Program) (hlen : pre.length=241)
    (o : Oracle) (s : MachineState) (hp : s.pc=241) (hh : s.halted=false) :
    machineSteps (pre++sumWordsFooterInstructions++tail) o 7 s=some (sumWordsFooterResult s) := by
  simp [sumWordsFooterInstructions,sumWordsFooterResult,sumWordsFooterCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

def sumWordsEmptyResult (s : MachineState) : MachineState :=
  {(s.write 13 0).write 15 (s.memory 19) with pc:=250,elapsed:=s.elapsed+68+wordLength (s.memory 19)}

theorem machineSteps_sumWords_empty_finish (pre tail : Program) (hlen : pre.length=248)
    (o : Oracle) (s : MachineState) (hp : s.pc=248) (hh : s.halted=false) :
    machineSteps (pre++sumWordsEmptyInstructions++tail) o 2 s=
      some {(s.write 13 0).write 15 (s.memory 19) with
        pc:=250,elapsed:=s.elapsed+50+wordLength (s.memory 19)} := by
  simp [sumWordsEmptyInstructions,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

/-- Width zero executes the actual branch and two footer controls, without appending any gate. -/
theorem machineSteps_sumWords_empty (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hB : s.memory 20=0) :
    machineSteps (sumWordsMachinePrefix++tail) o 3 s=some (sumWordsEmptyResult s) := by
  let pre := sumWordsHeaderInstructions++relocateProgram 9 sumWordsZeroPrefix++sumWordsPrepareInstructions++
    relocateProgram 34 addWordsMachinePrefix++sumWordsFooterInstructions
  have hlen : pre.length=248 := by
    simp [pre,sumWordsHeaderInstructions,sumWordsZeroPrefix_length,sumWordsPrepareInstructions,
      addWordsMachinePrefix_length,sumWordsFooterInstructions]
  let middle := {s with pc:=248,elapsed:=s.elapsed+18}
  have hfirst : machineSteps (sumWordsMachinePrefix++tail) o 1 s=some middle := by
    simp [middle,sumWordsMachinePrefix,sumWordsHeaderInstructions,machineSteps,machineStep,hp,hh,hB,
      instructionCost,Instruction.immediates,wordLength]
  have hfinish := machineSteps_sumWords_empty_finish pre tail hlen o middle rfl hh
  change machineSteps (sumWordsMachinePrefix++tail) o (1+2) s=_
  rw [machineSteps_add,hfirst,Option.bind_some]
  simpa only [pre,sumWordsMachinePrefix,middle,sumWordsEmptyResult,MachineState.write,
    show s.elapsed+18+50+wordLength (s.memory 19)=s.elapsed+68+wordLength (s.memory 19) by omega] using hfinish

end Autoformalization.ReLUQuadrature
