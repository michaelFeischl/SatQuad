module

public import Autoformalization.ReLUQuadrature.ReluBatchRecords

/-! Fixed forward ReLU-batch control blocks, including a literal zero-width exit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def reluBatchHeader : Program := [.branchZero 20 59,.literal 22 1]
def reluBatchPrepare : Program :=
  [.branchZero 13 61,.copy 4 15,.copy 5 23,.copy 6 20,.copy 7 30]
def reluBatchBeforeWord : Program := reluBatchHeader++reluBatchPrepare
def reluBatchFooter : Program := [.add 15 15 20,.add 23 23 20,.sub 13 13 22,.jump 2]
def reluBatchEmpty : Program := [.literal 13 0,.jump 61]
def reluBatchPrefix : Program := reluBatchBeforeWord++relocateProgram 7 reluMaskPrefix++reluBatchFooter++reluBatchEmpty

theorem reluBatchBeforeWord_length : reluBatchBeforeWord.length=7 := rfl
theorem reluBatchPrefix_length : reluBatchPrefix.length=61 := by
  simp [reluBatchPrefix,reluBatchBeforeWord_length,relocateProgram,reluMaskPrefix_length,reluBatchFooter,reluBatchEmpty]

def reluBatchInitResult (s : MachineState) : MachineState :=
  {s.write 22 1 with pc:=2,elapsed:=s.elapsed+26+wordLength (s.memory 20)}

theorem machineSteps_reluBatch_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hB : s.memory 20≠0) :
    machineSteps (reluBatchPrefix++tail) o 2 s=some (reluBatchInitResult s) := by
  simp [reluBatchPrefix,reluBatchBeforeWord,reluBatchHeader,reluBatchInitResult,
    machineSteps,machineStep,hp,hh,hB,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def reluBatchZeroResult (s : MachineState) : MachineState :=
  {s.write 13 0 with pc:=61,elapsed:=s.elapsed+55}

theorem machineSteps_reluBatch_zero (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hB : s.memory 20=0) :
    machineSteps (reluBatchPrefix++tail) o 3 s=some (reluBatchZeroResult s) := by
  have hc0 : (reluBatchPrefix++tail)[0]?=some (.branchZero 20 59) := rfl
  have hc59 : (reluBatchPrefix++tail)[59]?=some (.literal 13 0) := by
    simp [reluBatchPrefix,List.getElem?_append,reluBatchBeforeWord_length,relocateProgram,reluMaskPrefix_length,
      reluBatchFooter,reluBatchEmpty]
  have hc60 : (reluBatchPrefix++tail)[60]?=some (.jump 61) := by
    simp [reluBatchPrefix,List.getElem?_append,reluBatchBeforeWord_length,relocateProgram,reluMaskPrefix_length,
      reluBatchFooter,reluBatchEmpty]
  simp [machineSteps,machineStep,hp,hh,hB,hc0,hc59,hc60,reluBatchZeroResult,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]

def reluBatchPrepareCost (s : MachineState) : ℕ :=
  78+wordLength (s.memory 13)+wordLength (s.memory 15)+wordLength (s.memory 23)+
    wordLength (s.memory 20)+wordLength (s.memory 30)
def reluBatchPrepareResult (s : MachineState) : MachineState :=
  {(((s.write 4 (s.memory 15)).write 5 (s.memory 23)).write 6 (s.memory 20)).write 7 (s.memory 30) with
    pc:=7,elapsed:=s.elapsed+reluBatchPrepareCost s}

theorem machineSteps_reluBatch_prepare (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=2) (hh : s.halted=false) (hn : s.memory 13≠0) :
    machineSteps (reluBatchPrefix++tail) o 5 s=some (reluBatchPrepareResult s) := by
  simp [reluBatchPrefix,reluBatchBeforeWord,reluBatchHeader,reluBatchPrepare,reluBatchPrepareResult,reluBatchPrepareCost,
    machineSteps,machineStep,hp,hh,hn,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def reluBatchExitResult (s : MachineState) : MachineState :=
  {s with pc:=61,elapsed:=s.elapsed+17}

theorem machineSteps_reluBatch_exit (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=2) (hh : s.halted=false) (hn : s.memory 13=0) :
    machineSteps (reluBatchPrefix++tail) o 1 s=some (reluBatchExitResult s) := by
  simp [reluBatchPrefix,reluBatchBeforeWord,reluBatchHeader,reluBatchPrepare,reluBatchExitResult,
    machineSteps,machineStep,hp,hh,hn,instructionCost,Instruction.immediates,wordLength]

def reluBatchFooterCost (s : MachineState) : ℕ :=
  100+wordLength (s.memory 15)+wordLength (s.memory 23)+2*wordLength (s.memory 20)+wordLength (s.memory 13)
def reluBatchFooterResult (s : MachineState) : MachineState :=
  {((s.write 15 (s.memory 15+s.memory 20)).write 23 (s.memory 23+s.memory 20)).write 13 (s.memory 13-1) with
    pc:=2,elapsed:=s.elapsed+reluBatchFooterCost s}

theorem machineSteps_reluBatch_footer (pre tail : Program) (hlen : pre.length=55) (o : Oracle) (s : MachineState)
    (hp : s.pc=55) (hh : s.halted=false) (h22 : s.memory 22=1) :
    machineSteps (pre++reluBatchFooter++tail) o 4 s=some (reluBatchFooterResult s) := by
  simp [reluBatchFooter,reluBatchFooterResult,reluBatchFooterCost,machineSteps,machineStep,hp,hh,h22,
    hlen,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append]
  omega

end Autoformalization.ReLUQuadrature
