module

public import Autoformalization.ReLUQuadrature.MachineAppendGate
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Actual instruction blocks for an overlapping forward word shift and one false gate. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def shiftWordInit : Program :=
  [.literal 14 1,.literal 9 0,.literal 10 0,.literal 11 0,.copy 21 8,.copy 4 20,.copy 5 23]
def shiftWordBody : Program :=
  [.branchZero 4 24,.sub 4 4 14,.branchZero 4 23,.add 6 5 14,.load 7 6,
   .store 5 7,.add 5 5 14,.sub 4 4 14,.jump 16,.store 5 21]
def shiftWordPrefix : Program := shiftWordInit++relocateProgram 7 appendGatePrefix++shiftWordBody

theorem shiftWordPrefix_length : shiftWordPrefix.length=24 := by decide

def shiftWordInitCost (s : MachineState) : ℕ :=
  91+wordLength (s.memory 8)+wordLength (s.memory 20)+wordLength (s.memory 23)
def shiftWordInitResult (s : MachineState) : MachineState :=
  { ((((((s.write 14 1).write 9 0).write 10 0).write 11 0).write 21 (s.memory 8)).write
      4 (s.memory 20)).write 5 (s.memory 23) with
    pc:=7,elapsed:=s.elapsed+shiftWordInitCost s }

theorem machineSteps_shiftWord_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (shiftWordPrefix++tail) o 7 s=some (shiftWordInitResult s) := by
  simp [shiftWordPrefix,shiftWordInit,shiftWordInitCost,shiftWordInitResult,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

theorem machineSteps_shiftWord_empty (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=14) (hh : s.halted=false) (hz : s.memory 4=0) :
    machineSteps (shiftWordPrefix++tail) o 1 s=some {s with pc:=24,elapsed:=s.elapsed+19} := by
  simp [shiftWordPrefix,shiftWordInit,shiftWordBody,appendGatePrefix,relocateProgram,
    Instruction.relocate,machineSteps,machineStep,hp,hh,hz,instructionCost,Instruction.immediates,wordLength]

def shiftWordPrepareResult (s : MachineState) : MachineState :=
  { s.write 4 (s.memory 4-1) with pc:=16,elapsed:=s.elapsed+40+2*wordLength (s.memory 4) }

theorem machineSteps_shiftWord_prepare (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=14) (hh : s.halted=false) (hz : s.memory 4≠0) (hone : s.memory 14=1) :
    machineSteps (shiftWordPrefix++tail) o 2 s=some (shiftWordPrepareResult s) := by
  simp [shiftWordPrefix,shiftWordInit,shiftWordBody,appendGatePrefix,relocateProgram,
    Instruction.relocate,shiftWordPrepareResult,machineSteps,machineStep,hp,hh,hz,hone,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def shiftWordIterationCost (s : MachineState) : ℕ :=
  140+2*wordLength (s.memory 4)+3*wordLength (s.memory 5)+wordLength (s.memory 5+1)+
    2*wordLength (s.memory (s.memory 5+1))
def shiftWordIterationResult (s : MachineState) : MachineState :=
  { ((((s.write 6 (s.memory 5+1)).write 7 (s.memory (s.memory 5+1))).write
      (s.memory 5) (s.memory (s.memory 5+1))).write 5 (s.memory 5+1)).write 4 (s.memory 4-1) with
    pc:=16,elapsed:=s.elapsed+shiftWordIterationCost s }

theorem machineSteps_shiftWord_iteration (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=16) (hh : s.halted=false) (hz : s.memory 4≠0)
    (hone : s.memory 14=1) (hb : 32≤s.memory 5) :
    machineSteps (shiftWordPrefix++tail) o 7 s=some (shiftWordIterationResult s) := by
  have h4 : (4:ℕ)≠s.memory 5 := by omega
  have h5 : (5:ℕ)≠s.memory 5 := by omega
  have h6 : s.memory 5+1≠6 := by omega
  have h14 : (14:ℕ)≠s.memory 5 := by omega
  simp [shiftWordPrefix,shiftWordInit,shiftWordBody,appendGatePrefix,relocateProgram,
    Instruction.relocate,shiftWordIterationResult,shiftWordIterationCost,machineSteps,machineStep,
    hp,hh,hz,hone,MachineState.write,h4,h5,h6,h14,instructionCost,Instruction.immediates,wordLength]
  omega

def shiftWordFinishResult (s : MachineState) : MachineState :=
  { s.write (s.memory 5) (s.memory 21) with
    pc:=24,elapsed:=s.elapsed+40+wordLength (s.memory 5)+wordLength (s.memory 21) }

theorem machineSteps_shiftWord_finish (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=16) (hh : s.halted=false) (hz : s.memory 4=0) :
    machineSteps (shiftWordPrefix++tail) o 2 s=some (shiftWordFinishResult s) := by
  simp [shiftWordPrefix,shiftWordInit,shiftWordBody,appendGatePrefix,relocateProgram,
    Instruction.relocate,shiftWordFinishResult,machineSteps,machineStep,hp,hh,hz,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

theorem shiftWordIterationCost_le (s : MachineState) (cap : ℕ)
    (hc : s.memory 4≤cap) (hp : s.memory 5+1≤cap)
    (hv : s.memory (s.memory 5+1)≤cap) : shiftWordIterationCost s≤148*wordLength cap := by
  have h1 := wordLength_mono hc
  have h2 := wordLength_mono (show s.memory 5≤cap by omega)
  have h3 := wordLength_mono hp
  have h4 := wordLength_mono hv
  have h5 := wordLength_pos cap
  unfold shiftWordIterationCost
  omega

/-- Only the current table cell changes outside the four loop registers. -/
theorem shiftWordIterationResult_memory (s : MachineState) (a : ℕ)
    (h4 : a≠4) (h5 : a≠5) (h6 : a≠6) (h7 : a≠7) :
    (shiftWordIterationResult s).memory a =
      if a=s.memory 5 then s.memory (s.memory 5+1) else s.memory a := by
  simp [shiftWordIterationResult,MachineState.write,h4,h5,h6,h7]

end Autoformalization.ReLUQuadrature
