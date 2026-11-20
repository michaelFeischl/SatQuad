module

public import Autoformalization.ReLUQuadrature.MachineProduct
public import Autoformalization.ReLUQuadrature.NetworkRecords

/-! Literal instruction blocks for the architecture-product scan of the parsed layer RAM. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def architectureProductInit : Program :=
  [.copy 23 0,.copy 24 1,.copy 25 2,.copy 26 3,.literal 21 1,.literal 22 1]
def architectureProductPrepare : Program :=
  [.load 10 5,.branchZero 10 40,.add 15 5 22,.load 6 15,
   .add 15 15 22,.load 7 15,.copy 0 21,.add 1 7 22]
def architectureProductBridge : Program := [.copy 21 2,.copy 0 7,.add 1 6 22]
def architectureProductFooter : Program :=
  [.shiftLeft 2 2,.add 5 5 2,.literal 15 3,.add 5 5 15,.jump 6]
def architectureProductRestore : Program := [.copy 0 23,.copy 1 24,.copy 2 25,.copy 3 26]
def architectureProductPrefix : Program :=
  architectureProductInit ++ architectureProductPrepare ++ relocateProgram 14 productPrefix ++
    architectureProductBridge ++ relocateProgram 26 productPrefix ++
    architectureProductFooter ++ architectureProductRestore

theorem architectureProductPrefix_length : architectureProductPrefix.length=44 := by
  simp [architectureProductPrefix,architectureProductInit,architectureProductPrepare,
    architectureProductBridge,architectureProductFooter,architectureProductRestore,productPrefix_length]

def architectureInitCost (s : MachineState) : ℕ :=
  76+wordLength (s.memory 0)+wordLength (s.memory 1)+wordLength (s.memory 2)+wordLength (s.memory 3)
def architectureInitResult (s : MachineState) : MachineState :=
  { (((((s.write 23 (s.memory 0)).write 24 (s.memory 1)).write 25 (s.memory 2)).write
      26 (s.memory 3)).write 21 1).write 22 1 with
    pc:=6,elapsed:=s.elapsed+architectureInitCost s }

def architecturePrepareCost (s : MachineState) : ℕ :=
  150+2*wordLength (s.memory 5)+2*wordLength (s.memory 5+1)+wordLength (s.memory 5+2)+
    wordLength (s.memory (s.memory 5+1))+2*wordLength (s.memory (s.memory 5+2))+wordLength (s.memory 21)
def architecturePrepareResult (s : MachineState) : MachineState :=
  { (((((s.write 10 1).write 15 (s.memory 5+2)).write 6 (s.memory (s.memory 5+1))).write
      7 (s.memory (s.memory 5+2))).write 0 (s.memory 21)).write 1 (s.memory (s.memory 5+2)+1) with
    pc:=14,elapsed:=s.elapsed+architecturePrepareCost s }

def architectureBridgeCost (s : MachineState) : ℕ :=
  57+wordLength (s.memory 2)+wordLength (s.memory 7)+wordLength (s.memory 6)
def architectureBridgeResult (s : MachineState) : MachineState :=
  { ((s.write 21 (s.memory 2)).write 0 (s.memory 7)).write 1 (s.memory 6+1) with
    pc:=26,elapsed:=s.elapsed+architectureBridgeCost s }

def architectureFooterCost (s : MachineState) : ℕ :=
  104+wordLength (s.memory 2)+wordLength (s.memory 5)+wordLength (2*s.memory 2)+
    wordLength (s.memory 5+2*s.memory 2)
def architectureFooterResult (s : MachineState) : MachineState :=
  { ((s.write 2 (2*s.memory 2)).write 15 3).write 5 (s.memory 5+2*s.memory 2+3) with
    pc:=6,elapsed:=s.elapsed+architectureFooterCost s }

def architectureExitCost (s : MachineState) : ℕ :=
  117+wordLength (s.memory 5)+wordLength (s.memory 23)+wordLength (s.memory 24)+
    wordLength (s.memory 25)+wordLength (s.memory 26)
def architectureExitResult (s : MachineState) : MachineState :=
  { ((((s.write 10 0).write 0 (s.memory 23)).write 1 (s.memory 24)).write
      2 (s.memory 25)).write 3 (s.memory 26) with
    pc:=44,elapsed:=s.elapsed+architectureExitCost s }

theorem machineSteps_architecture_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (architectureProductPrefix++tail) o 6 s=some (architectureInitResult s) := by
  simp [architectureProductPrefix,architectureProductInit,machineSteps,machineStep,hp,hh,
    architectureInitResult,architectureInitCost,MachineState.write,instructionCost,
    Instruction.immediates,wordLength]
  omega

theorem machineSteps_architecture_prepare (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=6) (hh : s.halted=false) (hone : s.memory 22=1)
    (hbase : 32≤s.memory 5) (htag : s.memory (s.memory 5)=1) :
    machineSteps (architectureProductInit++architectureProductPrepare++tail) o 8 s=
      some (architecturePrepareResult s) := by
  have h10 : s.memory 5+1≠10 := by omega
  have h15 : s.memory 5+1≠15 := by omega
  have h10' : s.memory 5+2≠10 := by omega
  have h15' : s.memory 5+2≠15 := by omega
  have h6 : s.memory 5+2≠6 := by omega
  have hadd : s.memory 5+1+1=s.memory 5+2 := by omega
  simp [architectureProductInit,architectureProductPrepare,machineSteps,machineStep,hp,hh,
    hone,htag,architecturePrepareResult,architecturePrepareCost,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,h10,h15,h10',h15',h6,hadd]
  constructor
  · funext a
    by_cases h6 : a=6 <;> by_cases h15 : a=15 <;> simp [h6,h15]
  · omega

theorem machineSteps_architecture_bridge (pre tail : Program) (hlen : pre.length=23)
    (o : Oracle) (s : MachineState) (hp : s.pc=23) (hh : s.halted=false) (hone : s.memory 22=1) :
    machineSteps (pre++architectureProductBridge++tail) o 3 s=some (architectureBridgeResult s) := by
  simp [architectureProductBridge,machineSteps,machineStep,hp,hh,hone,
    architectureBridgeResult,architectureBridgeCost,MachineState.write,instructionCost,
    Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

theorem machineSteps_architecture_footer (pre tail : Program) (hlen : pre.length=35)
    (o : Oracle) (s : MachineState) (hp : s.pc=35) (hh : s.halted=false) :
    machineSteps (pre++architectureProductFooter++tail) o 5 s=some (architectureFooterResult s) := by
  simp [architectureProductFooter,machineSteps,machineStep,hp,hh,
    architectureFooterResult,architectureFooterCost,MachineState.write,instructionCost,
    Instruction.immediates,wordLength,List.getElem?_append,hlen]
  constructor
  · funext a
    by_cases h5 : a=5 <;> simp [h5]
  · omega

theorem machineSteps_architecture_exit (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=6) (hh : s.halted=false) (htag : s.memory (s.memory 5)=0) :
    machineSteps (architectureProductPrefix++tail) o 6 s=some (architectureExitResult s) := by
  simp [architectureProductPrefix,architectureProductInit,architectureProductPrepare,
    architectureProductBridge,architectureProductFooter,architectureProductRestore,
    relocateProgram,productPrefix,productSetup,multiplyPrefix,Instruction.relocate,
    machineSteps,machineStep,hp,hh,htag,architectureExitResult,architectureExitCost,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

/-- A product call from its actual global entry, including relocation addressing costs. -/
theorem machineSteps_architecture_product_block (pre tail : Program) (offset : ℕ)
    (hlen : pre.length=offset) (o : Oracle) (s : MachineState)
    (hp : s.pc=offset) (hh : s.halted=false) :
    ∃ steps result,
      steps≤7*(s.memory 1).bits.length+3 ∧
      machineSteps (pre++relocateProgram offset productPrefix++tail) o steps s=some result ∧
      result.pc=offset+9 ∧ result.halted=false ∧ result.memory 2=s.memory 0*s.memory 1 ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      (∀ a, 5≤a → result.memory a=s.memory a) ∧
      result.elapsed≤s.elapsed+250*((s.memory 1).bits.length+1)*
        (wordLength (s.memory 0)+wordLength (s.memory 1)+2)+steps*(3*wordLength offset) := by
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨steps,r,hs,hr,hrp,hrh,hm,hi,ha,ho,hq,hist,hmem,hcost⟩ :=
    machineSteps_product [] o localFrame rfl hh
  simp only [List.append_nil] at hr
  obtain ⟨e,he,hc⟩ := machineSteps_relocate pre productPrefix tail offset hlen o steps
    localFrame r hr s.elapsed
  have hentry : localFrame.relocate offset s.elapsed=s := by
    simp only [localFrame,MachineState.relocate,Nat.add_zero,← hp]
  rw [hentry] at he
  refine ⟨steps,r.relocate offset e,hs,he,?_,hrh,hm,hi,ha,ho,hq,hist,hmem,?_⟩
  · change offset+r.pc=offset+9
    rw [hrp]
  · change e+0≤s.elapsed+r.elapsed+steps*(3*wordLength offset) at hc
    change r.elapsed≤0+250*((s.memory 1).bits.length+1)*
      (wordLength (s.memory 0)+wordLength (s.memory 1)+2) at hcost
    change e≤_
    omega

end Autoformalization.ReLUQuadrature
