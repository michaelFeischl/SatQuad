module

public import Autoformalization.ReLUQuadrature.MachineCompareCell

/-! Literal false-carry initialization and control instructions of the whole comparator generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def comparatorInitSetup : Program :=
  [.literal 14 1,.literal 9 0,.literal 10 0,.literal 11 0,.copy 21 8]
def comparatorOne : Program := [.literal 22 1]
def comparatorLoopHeader : Program :=
  [.branchZero 7 217,.sub 4 4 22,.sub 5 5 22,.load 24 4,.load 25 5,.copy 26 21]
def comparatorFooter : Program := [.copy 21 29,.sub 7 7 22,.jump 13]
def comparatorBeforeLoop : Program := comparatorInitSetup++relocateProgram 5 appendGatePrefix++comparatorOne
def comparatorBeforeCell : Program := comparatorBeforeLoop++comparatorLoopHeader
def comparatorMachinePrefix : Program :=
  comparatorBeforeCell++relocateProgram 19 compareCellPrefix++comparatorFooter

theorem comparatorBeforeLoop_length : comparatorBeforeLoop.length=13 := by decide
theorem comparatorBeforeCell_length : comparatorBeforeCell.length=19 := by decide
theorem comparatorMachinePrefix_length : comparatorMachinePrefix.length=217 := by
  simp [comparatorMachinePrefix,comparatorBeforeCell_length,compareCellPrefix_length,comparatorFooter]

def comparatorInitResult (s : MachineState) : MachineState :=
  { ((((s.write 14 1).write 9 0).write 10 0).write 11 0).write 21 (s.memory 8) with
    pc:=5,elapsed:=s.elapsed+59+wordLength (s.memory 8) }

theorem machineSteps_comparator_setup (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (comparatorInitSetup++tail) o 5 s=some (comparatorInitResult s) := by
  simp [comparatorInitSetup,comparatorInitResult,machineSteps,machineStep,hp,hh,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

theorem machineSteps_comparator_one (pre tail : Program) (hlen : pre.length=12)
    (o : Oracle) (s : MachineState) (hp : s.pc=12) (hh : s.halted=false) :
    machineSteps (pre++comparatorOne++tail) o 1 s=
      some {s.write 22 1 with pc:=13,elapsed:=s.elapsed+16} := by
  simp [comparatorOne,machineSteps,machineStep,hp,hh,instructionCost,Instruction.immediates,
    wordLength,hlen,MachineState.write]

theorem machineSteps_comparator_zero (pre tail : Program) (hlen : pre.length=13)
    (o : Oracle) (s : MachineState) (hp : s.pc=13) (hh : s.halted=false) (hz : s.memory 7=0) :
    machineSteps (pre++comparatorLoopHeader++tail) o 1 s=
      some {s with pc:=217,elapsed:=s.elapsed+22} := by
  simp [comparatorLoopHeader,machineSteps,machineStep,hp,hh,hz,instructionCost,
    Instruction.immediates,wordLength,hlen]

def comparatorPrepareCost (s : MachineState) : ℕ :=
  126+wordLength (s.memory 7)+wordLength (s.memory 4)+wordLength (s.memory 5)+
    wordLength (s.memory 4-1)+wordLength (s.memory (s.memory 4-1))+
    wordLength (s.memory 5-1)+wordLength (s.memory (s.memory 5-1))+wordLength (s.memory 21)
def comparatorPrepareResult (s : MachineState) : MachineState :=
  { ((((s.write 4 (s.memory 4-1)).write 5 (s.memory 5-1)).write
      24 (s.memory (s.memory 4-1))).write 25 (s.memory (s.memory 5-1))).write 26 (s.memory 21) with
    pc:=19,elapsed:=s.elapsed+comparatorPrepareCost s }

theorem machineSteps_comparator_prepare (pre tail : Program) (hlen : pre.length=13)
    (o : Oracle) (s : MachineState) (hp : s.pc=13) (hh : s.halted=false)
    (hc : s.memory 7≠0) (hone : s.memory 22=1) (hL : 33 ≤ s.memory 4) (hR : 33 ≤ s.memory 5) :
    machineSteps (pre++comparatorLoopHeader++tail) o 6 s=some (comparatorPrepareResult s) := by
  have hL4 : s.memory 4-1≠4 := by omega
  have hL5 : s.memory 4-1≠5 := by omega
  have hR4 : s.memory 5-1≠4 := by omega
  have hR5 : s.memory 5-1≠5 := by omega
  have hR24 : s.memory 5-1≠24 := by omega
  simp [comparatorLoopHeader,comparatorPrepareResult,comparatorPrepareCost,machineSteps,machineStep,
    hp,hh,hc,hone,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    List.getElem?_append,hlen,hL4,hL5,hR4,hR5,hR24]
  omega

def comparatorFooterCost (s : MachineState) : ℕ :=
  80+wordLength (s.memory 29)+wordLength (s.memory 7)
def comparatorFooterResult (s : MachineState) : MachineState :=
  { (s.write 21 (s.memory 29)).write 7 (s.memory 7-1) with
    pc:=13,elapsed:=s.elapsed+comparatorFooterCost s }

theorem machineSteps_comparator_footer (pre tail : Program) (hlen : pre.length=214)
    (o : Oracle) (s : MachineState) (hp : s.pc=214) (hh : s.halted=false) (hone : s.memory 22=1) :
    machineSteps (pre++comparatorFooter++tail) o 3 s=some (comparatorFooterResult s) := by
  simp [comparatorFooter,comparatorFooterResult,comparatorFooterCost,machineSteps,machineStep,
    hp,hh,hone,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    List.getElem?_append,hlen]
  omega

theorem comparatorPrepareResult_memory (s : MachineState) (i : ℕ)
    (h4 : i≠4) (h5 : i≠5) (h24 : i≠24) (h25 : i≠25) (h26 : i≠26) :
    (comparatorPrepareResult s).memory i=s.memory i := by
  simp [comparatorPrepareResult,MachineState.write,h4,h5,h24,h25,h26]

end Autoformalization.ReLUQuadrature
