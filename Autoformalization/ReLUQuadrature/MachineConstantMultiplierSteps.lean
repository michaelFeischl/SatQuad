module

public import Autoformalization.ReLUQuadrature.MachineMultiplierStep
public import Autoformalization.ReLUQuadrature.MachineFill
public import Autoformalization.ReLUQuadrature.ConstantMultiplierLoopRecords

/-! Literal zero-word initialization, real coefficient loads and loop footer. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def constantMultiplierInitInstructions : Program :=
  [.literal 14 1,.literal 9 0,.literal 10 0,.literal 11 0,.copy 6 8,.copy 4 20,.copy 5 23]
def constantMultiplierLoadInstructions : Program := [.branchZero 13 253,.load 24 15]
def constantMultiplierFooterInstructions : Program :=
  [.literal 22 1,.add 15 15 22,.sub 13 13 22,.jump 20]
def constantMultiplierMachinePrefix : Program :=
  constantMultiplierInitInstructions++relocateProgram 7 appendGatePrefix++relocateProgram 14 fillPrefix++
    constantMultiplierLoadInstructions++relocateProgram 22 multiplierMachinePrefix++constantMultiplierFooterInstructions

theorem constantMultiplierMachinePrefix_length : constantMultiplierMachinePrefix.length=253 := by
  simp [constantMultiplierMachinePrefix,constantMultiplierInitInstructions,appendGatePrefix,fillPrefix,
    constantMultiplierLoadInstructions,multiplierMachinePrefix_length,constantMultiplierFooterInstructions]

def constantMultiplierInitCost (s : MachineState) : ℕ :=
  89+wordLength (s.memory 8)+wordLength (s.memory 20)+wordLength (s.memory 23)
def constantMultiplierInitResult (s : MachineState) : MachineState :=
  { ((((((s.write 14 1).write 9 0).write 10 0).write 11 0).write 6 (s.memory 8)).write
      4 (s.memory 20)).write 5 (s.memory 23) with pc:=7,elapsed:=s.elapsed+constantMultiplierInitCost s }

theorem machineSteps_constantMultiplier_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (constantMultiplierMachinePrefix++tail) o 7 s=some (constantMultiplierInitResult s) := by
  simp [constantMultiplierMachinePrefix,constantMultiplierInitInstructions,constantMultiplierInitCost,
    constantMultiplierInitResult,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  omega

def constantMultiplierLoadCost (s : MachineState) : ℕ :=
  44+wordLength (s.memory 13)+wordLength (s.memory 15)+wordLength (s.memory (s.memory 15))
def constantMultiplierLoadResult (s : MachineState) : MachineState :=
  {s.write 24 (s.memory (s.memory 15)) with pc:=22,elapsed:=s.elapsed+constantMultiplierLoadCost s}

theorem machineSteps_constantMultiplier_load (pre tail : Program) (hlen : pre.length=20)
    (o : Oracle) (s : MachineState) (hp : s.pc=20) (hh : s.halted=false) (hc : s.memory 13≠0) :
    machineSteps (pre++constantMultiplierLoadInstructions++tail) o 2 s=some (constantMultiplierLoadResult s) := by
  simp [constantMultiplierLoadInstructions,constantMultiplierLoadResult,constantMultiplierLoadCost,
    machineSteps,machineStep,hp,hh,hc,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append,hlen]
  omega

theorem machineSteps_constantMultiplier_exit (pre tail : Program) (hlen : pre.length=20)
    (o : Oracle) (s : MachineState) (hp : s.pc=20) (hh : s.halted=false) (hc : s.memory 13=0) :
    machineSteps (pre++constantMultiplierLoadInstructions++tail) o 1 s=
      some {s with pc:=253,elapsed:=s.elapsed+25} := by
  simp [constantMultiplierLoadInstructions,machineSteps,machineStep,hp,hh,hc,
    instructionCost,Instruction.immediates,wordLength,hlen]

def constantMultiplierFooterCost (s : MachineState) : ℕ :=
  111+wordLength (s.memory 15)+wordLength (s.memory 13)
def constantMultiplierFooterResult (s : MachineState) : MachineState :=
  {((s.write 22 1).write 15 (s.memory 15+1)).write 13 (s.memory 13-1) with
    pc:=20,elapsed:=s.elapsed+constantMultiplierFooterCost s}

theorem machineSteps_constantMultiplier_footer (pre tail : Program) (hlen : pre.length=249)
    (o : Oracle) (s : MachineState) (hp : s.pc=249) (hh : s.halted=false) :
    machineSteps (pre++constantMultiplierFooterInstructions++tail) o 4 s=some (constantMultiplierFooterResult s) := by
  simp [constantMultiplierFooterInstructions,constantMultiplierFooterResult,constantMultiplierFooterCost,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append,hlen]
  omega

end Autoformalization.ReLUQuadrature
