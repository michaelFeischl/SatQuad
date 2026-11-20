module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceHeader
public import Autoformalization.ReLUQuadrature.MachineStrideFill
public import Autoformalization.ReLUQuadrature.CompilerAddressWords

/-! Literal address arithmetic and metadata stores for the complete compiler layout. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def workspaceLayoutInit : Program := [.literal 6 64,.add 6 31 6]
def workspaceLayoutAdvance : Program := [.store 21 6,.add 21 21 22,.add 6 6 19]
def workspaceLayoutStrideSetup : Program := [.add 6 6 20,.copy 23 6,.literal 4 8,.copy 5 21]
def workspaceLayoutBeforeStride : Program := workspaceLayoutInit++workspaceLayoutAdvance++
  workspaceLayoutAdvance++workspaceLayoutAdvance++workspaceLayoutStrideSetup
def workspaceLayoutFinish : Program :=
  [.copy 21 5,.store 21 6,.add 21 21 22,.copy 30 6,.add 6 6 2,.add 6 6 22,
   .store 21 6,.add 21 21 22,.copy 12 6,.literal 5 64,.add 5 31 5,.copy 8 0]
def workspaceLayoutPrefix : Program := workspaceLayoutBeforeStride++
  relocateProgram 15 strideFillPrefix++workspaceLayoutFinish

theorem workspaceLayoutBeforeStride_length : workspaceLayoutBeforeStride.length=15 := by decide
theorem workspaceLayoutPrefix_length : workspaceLayoutPrefix.length=34 := by decide

def workspaceLayoutInitResult (s : MachineState) : MachineState :=
  {s.write 6 (s.memory 31+64) with pc:=2,elapsed:=s.elapsed+43+wordLength (s.memory 31)}

theorem machineSteps_workspaceLayout_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (workspaceLayoutPrefix++tail) o 2 s=some (workspaceLayoutInitResult s) := by
  simp [workspaceLayoutPrefix,workspaceLayoutBeforeStride,workspaceLayoutInit,workspaceLayoutInitResult,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases ha : a=6 <;> simp_all
  · omega

def workspaceLayoutAdvanceCost (pc : ℕ) (s : MachineState) : ℕ :=
  40+wordLength pc+2*wordLength (pc+1)+2*wordLength (pc+2)+wordLength (pc+3)+
    2*wordLength (s.memory 21)+2*wordLength (s.memory 6)+wordLength (s.memory 19)
def workspaceLayoutAdvanceResult (pc : ℕ) (s : MachineState) : MachineState :=
  { ((s.write (s.memory 21) (s.memory 6)).write 21 (s.memory 21+1)).write 6 (s.memory 6+s.memory 19) with
    pc:=pc+3,elapsed:=s.elapsed+workspaceLayoutAdvanceCost pc s }

/-- A repeated fixed block stores a real address and advances both actual metadata and buffer pointers. -/
theorem machineSteps_workspaceLayout_advance (pre tail : Program) (pc : ℕ) (hlen : pre.length=pc)
    (o : Oracle) (s : MachineState) (hp : s.pc=pc) (hh : s.halted=false)
    (h22 : s.memory 22=1) (hb : 32≤s.memory 21) :
    machineSteps (pre++(workspaceLayoutAdvance++tail)) o 3 s=some (workspaceLayoutAdvanceResult pc s) := by
  have hget0 : (pre++(workspaceLayoutAdvance++tail))[pc]?=some (.store 21 6) := by
    simp [workspaceLayoutAdvance,hlen]
  have hget1 : (pre++(workspaceLayoutAdvance++tail))[pc+1]?=some (.add 21 21 22) := by
    simp [workspaceLayoutAdvance,hlen]
  have hget2 : (pre++(workspaceLayoutAdvance++tail))[pc+2]?=some (.add 6 6 19) := by
    simp [workspaceLayoutAdvance,hlen]
  simp only [machineSteps,machineStep,hp,hh,Bool.false_eq_true,↓reduceIte,hget0,hget1,hget2,
    Option.bind_eq_bind,Option.bind_some,MachineState.write,instructionCost,Instruction.immediates,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,
    Nat.reduceAdd,Nat.reduceEqDiff,h22,
    show (21:ℕ)≠s.memory 21 by omega,show (22:ℕ)≠s.memory 21 by omega,
    show (6:ℕ)≠s.memory 21 by omega,show (19:ℕ)≠s.memory 21 by omega,
    show wordLength 6=3 from rfl,show wordLength 19=5 from rfl,show wordLength 21=5 from rfl,
    show wordLength 22=5 from rfl,show wordLength 1=1 from rfl,
    workspaceLayoutAdvanceResult,workspaceLayoutAdvanceCost]
  simp only [Option.some.injEq,MachineState.mk.injEq,and_true,true_and]
  clear hget0 hget1 hget2 hp hh h22 hb hlen pre tail o
  omega

def workspaceLayoutStrideSetupCost (s : MachineState) : ℕ :=
  77+wordLength (s.memory 6)+wordLength (s.memory 20)+wordLength (s.memory 6+s.memory 20)+wordLength (s.memory 21)
def workspaceLayoutStrideSetupResult (s : MachineState) : MachineState :=
  { (((s.write 6 (s.memory 6+s.memory 20)).write 23 (s.memory 6+s.memory 20)).write 4 8).write 5 (s.memory 21) with
    pc:=15,elapsed:=s.elapsed+workspaceLayoutStrideSetupCost s }

theorem machineSteps_workspaceLayout_strideSetup (pre tail : Program) (hlen : pre.length=11)
    (o : Oracle) (s : MachineState) (hp : s.pc=11) (hh : s.halted=false) :
    machineSteps (pre++workspaceLayoutStrideSetup++tail) o 4 s=some (workspaceLayoutStrideSetupResult s) := by
  simp [workspaceLayoutStrideSetup,workspaceLayoutStrideSetupResult,workspaceLayoutStrideSetupCost,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    List.getElem?_append,hlen]
  omega

def workspaceLayoutStore : Program := [.store 21 6,.add 21 21 22]
def workspaceLayoutStoreCost (pc : ℕ) (s : MachineState) : ℕ :=
  27+wordLength pc+2*wordLength (pc+1)+wordLength (pc+2)+
    2*wordLength (s.memory 21)+wordLength (s.memory 6)
def workspaceLayoutStoreResult (pc : ℕ) (s : MachineState) : MachineState :=
  { (s.write (s.memory 21) (s.memory 6)).write 21 (s.memory 21+1) with
    pc:=pc+2,elapsed:=s.elapsed+workspaceLayoutStoreCost pc s }

theorem machineSteps_workspaceLayout_store (pre tail : Program) (pc : ℕ) (hlen : pre.length=pc)
    (o : Oracle) (s : MachineState) (hp : s.pc=pc) (hh : s.halted=false)
    (h22 : s.memory 22=1) (hb : 32≤s.memory 21) :
    machineSteps (pre++(workspaceLayoutStore++tail)) o 2 s=some (workspaceLayoutStoreResult pc s) := by
  have hget0 : (pre++(workspaceLayoutStore++tail))[pc]?=some (.store 21 6) := by
    simp [workspaceLayoutStore,hlen]
  have hget1 : (pre++(workspaceLayoutStore++tail))[pc+1]?=some (.add 21 21 22) := by
    simp [workspaceLayoutStore,hlen]
  simp only [machineSteps,machineStep,hp,hh,Bool.false_eq_true,↓reduceIte,hget0,hget1,
    Option.bind_eq_bind,Option.bind_some,MachineState.write,instructionCost,Instruction.immediates,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,
    Nat.reduceAdd,h22,
    show (21:ℕ)≠s.memory 21 by omega,show (22:ℕ)≠s.memory 21 by omega,
    show wordLength 6=3 from rfl,show wordLength 21=5 from rfl,
    show wordLength 22=5 from rfl,show wordLength 1=1 from rfl,
    workspaceLayoutStoreResult,workspaceLayoutStoreCost]
  simp only [Option.some.injEq,MachineState.mk.injEq,and_true,true_and]
  omega

def workspaceLayoutCursorResult (s : MachineState) : MachineState :=
  {s.write 21 (s.memory 5) with pc:=23,elapsed:=s.elapsed+20+wordLength (s.memory 5)}

theorem machineSteps_workspaceLayout_cursor (pre tail : Program) (hlen : pre.length=22)
    (o : Oracle) (s : MachineState) (hp : s.pc=22) (hh : s.halted=false) :
    machineSteps (pre++[.copy 21 5]++tail) o 1 s=some (workspaceLayoutCursorResult s) := by
  simp [workspaceLayoutCursorResult,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,hlen]
  omega

def workspaceLayoutMagnitudeResult (s : MachineState) : MachineState :=
  {s.write 30 (s.memory 6) with pc:=26,elapsed:=s.elapsed+20+wordLength (s.memory 6)}

theorem machineSteps_workspaceLayout_magnitude (pre tail : Program) (hlen : pre.length=25)
    (o : Oracle) (s : MachineState) (hp : s.pc=25) (hh : s.halted=false) :
    machineSteps (pre++[.copy 30 6]++tail) o 1 s=some (workspaceLayoutMagnitudeResult s) := by
  simp [workspaceLayoutMagnitudeResult,machineSteps,machineStep,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,hlen]
  omega

def workspaceLayoutGateSetup : Program := [.add 6 6 2,.add 6 6 22]
def workspaceLayoutGateSetupCost (s : MachineState) : ℕ :=
  44+wordLength (s.memory 6)+wordLength (s.memory 2)+wordLength (s.memory 6+s.memory 2)
def workspaceLayoutGateSetupResult (s : MachineState) : MachineState :=
  {s.write 6 (s.memory 6+s.memory 2+1) with pc:=28,elapsed:=s.elapsed+workspaceLayoutGateSetupCost s}

theorem machineSteps_workspaceLayout_gateSetup (pre tail : Program) (hlen : pre.length=26)
    (o : Oracle) (s : MachineState) (hp : s.pc=26) (hh : s.halted=false) (h22 : s.memory 22=1) :
    machineSteps (pre++workspaceLayoutGateSetup++tail) o 2 s=some (workspaceLayoutGateSetupResult s) := by
  simp [workspaceLayoutGateSetup,workspaceLayoutGateSetupResult,workspaceLayoutGateSetupCost,
    machineSteps,machineStep,hp,hh,h22,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    List.getElem?_append,hlen]
  constructor
  · funext a
    by_cases ha : a=6 <;> simp_all
  · omega

def workspaceLayoutControls : Program := [.copy 12 6,.literal 5 64,.add 5 31 5,.copy 8 0]
def workspaceLayoutControlsCost (s : MachineState) : ℕ :=
  99+wordLength (s.memory 6)+wordLength (s.memory 31)+wordLength (s.memory 0)
def workspaceLayoutControlsResult (s : MachineState) : MachineState :=
  { ((s.write 12 (s.memory 6)).write 5 (s.memory 31+64)).write 8 (s.memory 0) with
    pc:=34,elapsed:=s.elapsed+workspaceLayoutControlsCost s }

theorem machineSteps_workspaceLayout_controls (pre tail : Program) (hlen : pre.length=30)
    (o : Oracle) (s : MachineState) (hp : s.pc=30) (hh : s.halted=false) :
    machineSteps (pre++workspaceLayoutControls++tail) o 4 s=some (workspaceLayoutControlsResult s) := by
  simp [workspaceLayoutControls,workspaceLayoutControlsResult,workspaceLayoutControlsCost,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    List.getElem?_append,hlen]
  constructor
  · funext a
    by_cases h8 : a=8 <;> by_cases h5 : a=5 <;> by_cases h12 : a=12 <;> simp_all
  · omega

end Autoformalization.ReLUQuadrature
