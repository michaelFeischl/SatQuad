module

public import Autoformalization.ReLUQuadrature.MachineLayerDimensions
public import Autoformalization.ReLUQuadrature.MachineNeuronTermsMemory
public import Autoformalization.ReLUQuadrature.MachineSumStore

/-! Fixed forward affine-layer code. Every affine row precedes any separate ReLU stage. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Persistent layer data occupies metadata slots32..39; the saved scale uses51. -/
def affineLayerDimensionSaves : List (ℕ × ℕ) :=
  [(9,32),(10,33),(11,34),(15,35),(14,37),(13,38),(11,39)]
def affineLayerTermLoads : List (ℕ × ℕ) := [(10,33),(13,38),(14,37),(17,51),(19,8)]
def affineLayerSumLoads : List (ℕ × ℕ) := [(19,10),(23,17),(31,18),(3,36)]
def affineLayerRestoreLoads : List (ℕ × ℕ) :=
  [(9,32),(10,33),(11,34),(15,35),(17,51),(19,8),(13,38),(14,37)]

def affineLayerSaveScale : Program := neuronStoreMetadata 17 51
def affineLayerSaveDimensions : Program := neuronStoresProgram affineLayerDimensionSaves
def affineLayerOutputSetup : Program := neuronLoadMetadata 13 9++neuronStoreMetadata 13 36
def affineLayerLoopTest : Program := neuronLoadMetadata 13 39++[.branchZero 13 1121]
def affineLayerZeroPorts : Program := [.literal 1 0,.literal 2 0,.literal 3 0]
def affineLayerTermSetup : Program :=
  neuronLoadsProgram affineLayerTermLoads++affineLayerZeroPorts
def affineLayerSaveWeight : Program := neuronStoreMetadata 13 38
def affineLayerSumIncrement : Program := [.literal 22 1,.add 18 18 22]
def affineLayerBiasAdvance : Program := [.literal 22 2,.add 13 13 22]
def affineLayerCountDecrement : Program := [.literal 22 1,.sub 13 13 22]
def affineLayerSumSetup : Program :=
  neuronLoadMetadata 18 33++affineLayerSumIncrement++
  neuronLoadsProgram affineLayerSumLoads
def affineLayerFooter : Program :=
  neuronLoadMetadata 13 37++affineLayerBiasAdvance++neuronStoreMetadata 13 37++
  neuronStoreMetadata 6 36++neuronLoadMetadata 13 39++affineLayerCountDecrement++
  neuronStoreMetadata 13 39++[.jump 54]
def affineLayerRestore : Program := neuronLoadsProgram affineLayerRestoreLoads

def affineLayerBeforeDimensions : Program := affineLayerSaveScale
def affineLayerBeforeSaves : Program :=
  affineLayerBeforeDimensions++relocateProgram 3 layerDimensionsPrefix
def affineLayerBeforeOutput : Program := affineLayerBeforeSaves++affineLayerSaveDimensions
def affineLayerBeforeLoop : Program := affineLayerBeforeOutput++affineLayerOutputSetup
def affineLayerBeforeTermSetup : Program := affineLayerBeforeLoop++affineLayerLoopTest
def affineLayerBeforeTerms : Program := affineLayerBeforeTermSetup++affineLayerTermSetup
def affineLayerBeforeWeightSave : Program := affineLayerBeforeTerms++relocateProgram 76 neuronTermsPrefix
def affineLayerBeforeSumSetup : Program := affineLayerBeforeWeightSave++affineLayerSaveWeight
def affineLayerBeforeSum : Program := affineLayerBeforeSumSetup++affineLayerSumSetup
def affineLayerBeforeFooter : Program := affineLayerBeforeSum++relocateProgram 840 sumStorePrefix
def affineLayerBeforeRestore : Program := affineLayerBeforeFooter++affineLayerFooter
/-- A finite literal program, chosen independently of the layer and all numeric input parameters. -/
def affineLayerPrefix : Program := affineLayerBeforeRestore++affineLayerRestore

theorem affineLayerSaveScale_length : affineLayerSaveScale.length=3 := rfl
theorem affineLayerSaveDimensions_length : affineLayerSaveDimensions.length=21 := by
  rw [affineLayerSaveDimensions,neuronStoresProgram_length]; rfl
theorem affineLayerOutputSetup_length : affineLayerOutputSetup.length=6 := rfl
theorem affineLayerLoopTest_length : affineLayerLoopTest.length=4 := rfl
theorem affineLayerTermSetup_length : affineLayerTermSetup.length=18 := by
  simp only [affineLayerTermSetup,List.length_append,neuronLoadsProgram_length]
  rfl
theorem affineLayerSaveWeight_length : affineLayerSaveWeight.length=3 := rfl
theorem affineLayerSumSetup_length : affineLayerSumSetup.length=17 := rfl
theorem affineLayerFooter_length : affineLayerFooter.length=20 := rfl
theorem affineLayerRestore_length : affineLayerRestore.length=24 := by
  rw [affineLayerRestore,neuronLoadsProgram_length]; rfl

theorem affineLayerBeforeDimensions_length : affineLayerBeforeDimensions.length=3 := rfl
theorem affineLayerBeforeSaves_length : affineLayerBeforeSaves.length=27 := by
  simp [affineLayerBeforeSaves,affineLayerBeforeDimensions_length,layerDimensionsPrefix_length]
theorem affineLayerBeforeOutput_length : affineLayerBeforeOutput.length=48 := by
  simp [affineLayerBeforeOutput,affineLayerBeforeSaves_length,affineLayerSaveDimensions_length]
theorem affineLayerBeforeLoop_length : affineLayerBeforeLoop.length=54 := by
  simp [affineLayerBeforeLoop,affineLayerBeforeOutput_length,affineLayerOutputSetup_length]
theorem affineLayerBeforeTermSetup_length : affineLayerBeforeTermSetup.length=58 := by
  simp [affineLayerBeforeTermSetup,affineLayerBeforeLoop_length,affineLayerLoopTest_length]
theorem affineLayerBeforeTerms_length : affineLayerBeforeTerms.length=76 := by
  simp [affineLayerBeforeTerms,affineLayerBeforeTermSetup_length,affineLayerTermSetup_length]
theorem affineLayerBeforeWeightSave_length : affineLayerBeforeWeightSave.length=820 := by
  simp [affineLayerBeforeWeightSave,affineLayerBeforeTerms_length,neuronTermsPrefix_length]
theorem affineLayerBeforeSumSetup_length : affineLayerBeforeSumSetup.length=823 := by
  simp [affineLayerBeforeSumSetup,affineLayerBeforeWeightSave_length,affineLayerSaveWeight_length]
theorem affineLayerBeforeSum_length : affineLayerBeforeSum.length=840 := by
  simp [affineLayerBeforeSum,affineLayerBeforeSumSetup_length,affineLayerSumSetup_length]
theorem affineLayerBeforeFooter_length : affineLayerBeforeFooter.length=1101 := by
  simp [affineLayerBeforeFooter,affineLayerBeforeSum_length,sumStorePrefix_length]
theorem affineLayerBeforeRestore_length : affineLayerBeforeRestore.length=1121 := by
  simp [affineLayerBeforeRestore,affineLayerBeforeFooter_length,affineLayerFooter_length]
theorem affineLayerPrefix_length : affineLayerPrefix.length=1145 := by
  simp [affineLayerPrefix,affineLayerBeforeRestore_length,affineLayerRestore_length]

def affineLayerLoopBody : Program := affineLayerTermSetup++relocateProgram 76 neuronTermsPrefix++
  affineLayerSaveWeight++affineLayerSumSetup++relocateProgram 840 sumStorePrefix++affineLayerFooter

theorem affineLayerLoopBody_length : affineLayerLoopBody.length=1063 := by
  simp [affineLayerLoopBody,affineLayerTermSetup_length,neuronTermsPrefix_length,
    affineLayerSaveWeight_length,affineLayerSumSetup_length,sumStorePrefix_length,affineLayerFooter_length]

theorem affineLayerPrefix_phases : affineLayerPrefix=
    affineLayerBeforeLoop++affineLayerLoopTest++affineLayerLoopBody++affineLayerRestore := by
  simp only [affineLayerPrefix,affineLayerBeforeRestore,affineLayerBeforeFooter,affineLayerBeforeSum,
    affineLayerBeforeSumSetup,affineLayerBeforeWeightSave,affineLayerBeforeTerms,
    affineLayerBeforeTermSetup,affineLayerLoopBody,List.append_assoc]

def affineLayerTestCost (s : MachineState) : ℕ :=
  112+wordLength (s.memory 0)+wordLength (s.memory 0+39)+2*wordLength (s.memory (s.memory 0+39))
def affineLayerTestResult (s : MachineState) : MachineState :=
  {(s.write 16 (s.memory 0+39)).write 13 (s.memory (s.memory 0+39)) with
    pc:=if s.memory (s.memory 0+39)=0 then 1121 else 58,
    elapsed:=s.elapsed+affineLayerTestCost s}

theorem machineSteps_affineLayer_test (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=54) (hp : s.pc=54) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++affineLayerLoopTest++tail) o 4 s=some (affineLayerTestResult s) := by
  have ha : s.memory 0+39≠16 := by omega
  by_cases hz : s.memory (s.memory 0+39)=0 <;>
    simp [affineLayerLoopTest,neuronLoadMetadata,affineLayerTestResult,affineLayerTestCost,
      machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
      wordLength,List.getElem?_append,ha,hz]
  all_goals
    constructor
    · funext a
      by_cases h16 : a=16 <;> simp [h16]
    · omega

def affineLayerZeroPortsResult (s : MachineState) : MachineState :=
  {((s.write 1 0).write 2 0).write 3 0 with pc:=76,elapsed:=s.elapsed+56}
theorem machineSteps_affineLayer_zeroPorts (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=73) (hp : s.pc=73) (hh : s.halted=false) :
    machineSteps (pre++affineLayerZeroPorts++tail) o 3 s=some (affineLayerZeroPortsResult s) := by
  simp [affineLayerZeroPorts,affineLayerZeroPortsResult,machineSteps,machineStep,hp,hh,hlen,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append]

def affineLayerSumIncrementResult (s : MachineState) : MachineState :=
  {(s.write 22 1).write 18 (s.memory 18+1) with
    pc:=828,elapsed:=s.elapsed+66+wordLength (s.memory 18)}
theorem machineSteps_affineLayer_sumIncrement (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=826) (hp : s.pc=826) (hh : s.halted=false) :
    machineSteps (pre++affineLayerSumIncrement++tail) o 2 s=some (affineLayerSumIncrementResult s) := by
  simp [affineLayerSumIncrement,affineLayerSumIncrementResult,machineSteps,machineStep,hp,hh,hlen,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append]
  omega

def affineLayerBiasAdvanceResult (s : MachineState) : MachineState :=
  {(s.write 22 2).write 13 (s.memory 13+2) with
    pc:=1106,elapsed:=s.elapsed+71+wordLength (s.memory 13)}
theorem machineSteps_affineLayer_biasAdvance (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1104) (hp : s.pc=1104) (hh : s.halted=false) :
    machineSteps (pre++affineLayerBiasAdvance++tail) o 2 s=some (affineLayerBiasAdvanceResult s) := by
  simp [affineLayerBiasAdvance,affineLayerBiasAdvanceResult,machineSteps,machineStep,hp,hh,hlen,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append]
  omega

def affineLayerCountDecrementResult (s : MachineState) : MachineState :=
  {(s.write 22 1).write 13 (s.memory 13-1) with
    pc:=1117,elapsed:=s.elapsed+68+wordLength (s.memory 13)}
theorem machineSteps_affineLayer_countDecrement (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1115) (hp : s.pc=1115) (hh : s.halted=false) :
    machineSteps (pre++affineLayerCountDecrement++tail) o 2 s=some (affineLayerCountDecrementResult s) := by
  simp [affineLayerCountDecrement,affineLayerCountDecrementResult,machineSteps,machineStep,hp,hh,hlen,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append]
  omega

theorem machineSteps_affineLayer_jump (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1120) (hp : s.pc=1120) (hh : s.halted=false) :
    machineSteps (pre++[.jump 54]++tail) o 1 s=some {s with pc:=54,elapsed:=s.elapsed+30} := by
  simp [machineSteps,machineStep,hp,hh,hlen,instructionCost,Instruction.immediates,wordLength]

def affineLayerFooterCost (s : MachineState) : ℕ :=
  733+5*wordLength (s.memory 0)+2*wordLength (s.memory 0+37)+wordLength (s.memory 0+36)+
    2*wordLength (s.memory 0+39)+2*wordLength (s.memory (s.memory 0+37))+
    wordLength (s.memory (s.memory 0+37)+2)+wordLength (s.memory 6)+
    2*wordLength (s.memory (s.memory 0+39))+wordLength (s.memory (s.memory 0+39)-1)

def affineLayerFooterResult (s : MachineState) : MachineState :=
  { (((((s.write 16 (s.memory 0+39)).write 13 (s.memory (s.memory 0+39)-1)).write 22 1).write
      (s.memory 0+37) (s.memory (s.memory 0+37)+2)).write (s.memory 0+36) (s.memory 6)).write
      (s.memory 0+39) (s.memory (s.memory 0+39)-1) with
    pc:=54,elapsed:=s.elapsed+affineLayerFooterCost s }

private def affineFooterBiasBlock : Program :=
  neuronLoadMetadata 13 37++affineLayerBiasAdvance++neuronStoreMetadata 13 37
private def affineFooterTailBlock : Program :=
  neuronStoreMetadata 6 36++neuronLoadMetadata 13 39++affineLayerCountDecrement++
  neuronStoreMetadata 13 39++[.jump 54]
private def affineFooterBiasResult (s : MachineState) : MachineState :=
  { (((s.write 16 (s.memory 0+37)).write 13 (s.memory (s.memory 0+37)+2)).write 22 2).write
      (s.memory 0+37) (s.memory (s.memory 0+37)+2) with
    pc:=1109,elapsed:=s.elapsed+297+2*wordLength (s.memory 0)+2*wordLength (s.memory 0+37)+
      2*wordLength (s.memory (s.memory 0+37))+wordLength (s.memory (s.memory 0+37)+2) }
private def affineFooterTailResult (s : MachineState) : MachineState :=
  { ((((s.write 16 (s.memory 0+39)).write 13 (s.memory (s.memory 0+39)-1)).write 22 1).write
      (s.memory 0+36) (s.memory 6)).write (s.memory 0+39) (s.memory (s.memory 0+39)-1) with
    pc:=54,elapsed:=s.elapsed+436+3*wordLength (s.memory 0)+wordLength (s.memory 0+36)+
      2*wordLength (s.memory 0+39)+wordLength (s.memory 6)+2*wordLength (s.memory (s.memory 0+39))+
      wordLength (s.memory (s.memory 0+39)-1) }

private theorem machineSteps_affineFooter_bias (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1101) (hp : s.pc=1101) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++affineFooterBiasBlock++tail) o 8 s=some (affineFooterBiasResult s) := by
  have h16 : s.memory 0+37 ≠ 16 := by omega
  have h0 : 0 ≠ s.memory 0+37 := by omega
  have h13 : 13 ≠ s.memory 0+37 := by omega
  have h22 : 22 ≠ s.memory 0+37 := by omega
  have get0 : (pre++affineFooterBiasBlock++tail)[1101]?=some (.literal 16 37) := by
    simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,
      hlen]
  have get1 : (pre++affineFooterBiasBlock++tail)[1102]?=some (.add 16 0 16) := by
    simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,
      List.getElem?_append,hlen]
  have get2 : (pre++affineFooterBiasBlock++tail)[1103]?=some (.load 13 16) := by
    simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,
      List.getElem?_append,hlen]
  have get3 : (pre++affineFooterBiasBlock++tail)[1104]?=some (.literal 22 2) := by
    simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,
      List.getElem?_append,hlen]
  have get4 : (pre++affineFooterBiasBlock++tail)[1105]?=some (.add 13 13 22) := by
    simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,
      List.getElem?_append,hlen]
  have get5 : (pre++affineFooterBiasBlock++tail)[1106]?=some (.literal 16 37) := by
    simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,
      List.getElem?_append,hlen]
  have get6 : (pre++affineFooterBiasBlock++tail)[1107]?=some (.add 16 0 16) := by
    simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,
      List.getElem?_append,hlen]
  have get7 : (pre++affineFooterBiasBlock++tail)[1108]?=some (.store 16 13) := by
    simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,
      List.getElem?_append,hlen]
  simp only [affineFooterBiasResult,machineSteps,machineStep,hp,hh,Bool.false_eq_true,↓reduceIte,
    Nat.reduceAdd,get0,get1,get2,get3,get4,get5,get6,get7,Option.bind_eq_bind,Option.bind_some,
    MachineState.write,Nat.reduceEqDiff,instructionCost,Instruction.immediates,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,h16,Option.some.injEq,MachineState.mk.injEq,
    and_true,true_and,
    show wordLength 0=1 from rfl,
    show wordLength 2=2 from rfl,
    show wordLength 13=4 from rfl,
    show wordLength 16=5 from rfl,
    show wordLength 22=5 from rfl,
    show wordLength 37=6 from rfl,
    show wordLength 1101=11 from rfl,
    show wordLength 1102=11 from rfl,
    show wordLength 1103=11 from rfl,
    show wordLength 1104=11 from rfl,
    show wordLength 1105=11 from rfl,
    show wordLength 1106=11 from rfl,
    show wordLength 1107=11 from rfl,
    show wordLength 1108=11 from rfl,
    show wordLength 1109=11 from rfl]
  constructor
  · funext a
    by_cases h37 : a=s.memory 0+37
    · simp [h37]
    by_cases h13' : a=13 <;> by_cases h16' : a=16 <;> by_cases h22' : a=22 <;>
      simp [h37,h13',h16',h22']
  · omega

private def affineFooterReadBlock : Program := neuronStoreMetadata 6 36++neuronLoadMetadata 13 39
private def affineFooterUpdateBlock : Program :=
  affineLayerCountDecrement++neuronStoreMetadata 13 39++[.jump 54]
private def affineFooterReadResult (s : MachineState) : MachineState :=
  { ((s.write (s.memory 0+36) (s.memory 6)).write 16 (s.memory 0+39)).write
      13 (s.memory (s.memory 0+39)) with
    pc:=1115,elapsed:=s.elapsed+225+2*wordLength (s.memory 0)+wordLength (s.memory 0+36)+
      wordLength (s.memory 0+39)+wordLength (s.memory 6)+wordLength (s.memory (s.memory 0+39)) }
private def affineFooterUpdateResult (s : MachineState) : MachineState :=
  { (((s.write 22 1).write 13 (s.memory 13-1)).write 16 (s.memory 0+39)).write
      (s.memory 0+39) (s.memory 13-1) with
    pc:=54,elapsed:=s.elapsed+211+wordLength (s.memory 0)+wordLength (s.memory 0+39)+
      wordLength (s.memory 13)+wordLength (s.memory 13-1) }

private theorem machineSteps_affineFooter_read (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1109) (hp : s.pc=1109) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++affineFooterReadBlock++tail) o 6 s=some (affineFooterReadResult s) := by
  have h0 : 0 ≠ s.memory 0+36 := by omega
  have h6 : 6 ≠ s.memory 0+36 := by omega
  have h16 : 16 ≠ s.memory 0+36 := by omega
  have h16' : s.memory 0+39 ≠ 16 := by omega
  simp [affineFooterReadBlock,neuronLoadMetadata,neuronStoreMetadata,affineFooterReadResult,
    machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append,h16']
  constructor
  · funext a
    by_cases h36 : a=s.memory 0+36
    · simp [h36,show s.memory 0+36 ≠ 13 by omega,Ne.symm h16]
    by_cases h13 : a=13 <;> by_cases h16 : a=16 <;> simp [h36,h13,h16]
  · omega

private theorem machineSteps_affineFooter_update (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1115) (hp : s.pc=1115) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++affineFooterUpdateBlock++tail) o 6 s=some (affineFooterUpdateResult s) := by
  have h0 : 0 ≠ s.memory 0+39 := by omega
  simp [affineFooterUpdateBlock,neuronStoreMetadata,affineLayerCountDecrement,affineFooterUpdateResult,
    machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append]
  constructor
  · funext a
    by_cases h39 : a=s.memory 0+39
    · simp [h39]
    by_cases h13 : a=13 <;> by_cases h16 : a=16 <;> by_cases h22 : a=22 <;>
      simp [h39,h13,h16,h22]
  · omega

private theorem machineSteps_affineFooter_tail (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1109) (hp : s.pc=1109) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++affineFooterTailBlock++tail) o 12 s=some (affineFooterTailResult s) := by
  have heq : affineFooterTailBlock=affineFooterReadBlock++affineFooterUpdateBlock := by
    simp only [affineFooterTailBlock,affineFooterReadBlock,affineFooterUpdateBlock,List.append_assoc]
  have first := machineSteps_affineFooter_read pre (affineFooterUpdateBlock++tail) o s hlen hp hh hE
  have e0 : (affineFooterReadResult s).memory 0=s.memory 0 := by
    simp [affineFooterReadResult,MachineState.write]
  have second := machineSteps_affineFooter_update (pre++affineFooterReadBlock) tail o (affineFooterReadResult s)
    (by simp [affineFooterReadBlock,neuronLoadMetadata,neuronStoreMetadata,hlen]) rfl hh (by rw [e0]; exact hE)
  rw [heq,show 12=6+6 from rfl,machineSteps_add]
  rw [show machineSteps (pre++(affineFooterReadBlock++affineFooterUpdateBlock)++tail) o 6 s=
    some (affineFooterReadResult s) from by simpa only [List.append_assoc] using first,Option.bind_some]
  have second' : machineSteps (pre++(affineFooterReadBlock++affineFooterUpdateBlock)++tail) o 6
      (affineFooterReadResult s)=some (affineFooterUpdateResult (affineFooterReadResult s)) := by
    simpa only [List.append_assoc] using second
  rw [second']
  apply congrArg some
  simp [affineFooterUpdateResult,affineFooterReadResult,affineFooterTailResult,MachineState.write]
  constructor
  · funext a
    by_cases h39 : a=s.memory 0+39
    · simp [h39]
    by_cases h36 : a=s.memory 0+36
    · simp [h36,show s.memory 0+36 ≠ 13 by omega,show s.memory 0+36 ≠ 16 by omega,
        show s.memory 0+36 ≠ 22 by omega]
    by_cases h13 : a=13 <;> by_cases h16 : a=16 <;> by_cases h22 : a=22 <;>
      simp [h39,h36,h13,h16,h22]
  · omega

/-- All persistent updates are performed by the literal footer; no next-row state is supplied. -/
theorem machineSteps_affineLayer_footer (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1101) (hp : s.pc=1101) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++affineLayerFooter++tail) o 20 s=some (affineLayerFooterResult s) := by
  have heq : affineLayerFooter=affineFooterBiasBlock++affineFooterTailBlock := by
    simp only [affineLayerFooter,affineFooterBiasBlock,affineFooterTailBlock,List.append_assoc]
  have first := machineSteps_affineFooter_bias pre (affineFooterTailBlock++tail) o s hlen hp hh hE
  have e0 : (affineFooterBiasResult s).memory 0=s.memory 0 := by
    simp [affineFooterBiasResult,MachineState.write]
  have second := machineSteps_affineFooter_tail (pre++affineFooterBiasBlock) tail o (affineFooterBiasResult s)
    (by simp [affineFooterBiasBlock,neuronLoadMetadata,neuronStoreMetadata,affineLayerBiasAdvance,hlen])
    rfl hh (by rw [e0]; exact hE)
  rw [heq,show 20=8+12 from rfl,machineSteps_add]
  rw [show machineSteps (pre++(affineFooterBiasBlock++affineFooterTailBlock)++tail) o 8 s=
    some (affineFooterBiasResult s) from by simpa only [List.append_assoc] using first,Option.bind_some]
  have second' : machineSteps (pre++(affineFooterBiasBlock++affineFooterTailBlock)++tail) o 12
      (affineFooterBiasResult s)=some (affineFooterTailResult (affineFooterBiasResult s)) := by
    simpa only [List.append_assoc] using second
  rw [second']
  congr 1
  have h0 (n : ℕ) : 0 ≠ s.memory 0+n := by omega
  have h6 (n : ℕ) : 6 ≠ s.memory 0+n := by omega
  have h13 (n : ℕ) : s.memory 0+n ≠ 13 := by omega
  have h16 (n : ℕ) : s.memory 0+n ≠ 16 := by omega
  have h22 (n : ℕ) : s.memory 0+n ≠ 22 := by omega
  simp [affineFooterTailResult,affineFooterBiasResult,affineLayerFooterResult,affineLayerFooterCost,
    MachineState.write,h13,h16,h22]
  constructor
  · funext a
    by_cases h39 : a=s.memory 0+39
    · simp [h39]
    by_cases h36 : a=s.memory 0+36
    · simp [h36]
    by_cases h37 : a=s.memory 0+37
    · simp [h37,h13,h16,h22]
    by_cases h13' : a=13 <;> by_cases h16' : a=16 <;> by_cases h22' : a=22 <;>
      simp [h39,h36,h37,h13',h16',h22']
  · omega

theorem affineLayerFooterResult_memory (s : MachineState) (a : ℕ)
    (h13 : a ≠ 13) (h16 : a ≠ 16) (h22 : a ≠ 22)
    (h36 : a ≠ s.memory 0+36) (h37 : a ≠ s.memory 0+37) (h39 : a ≠ s.memory 0+39) :
    (affineLayerFooterResult s).memory a=s.memory a := by
  simp only [affineLayerFooterResult,MachineState.write,h13,h16,h22,h36,h37,h39,↓reduceIte]

theorem affineLayerFooterCost_le (s : MachineState) (cap : ℕ)
    (hEC : s.memory 0+39 ≤ cap) (hBP : s.memory (s.memory 0+37)+2 ≤ cap)
    (hD : s.memory 6 ≤ cap) (hcount : s.memory (s.memory 0+39) ≤ cap) :
    affineLayerFooterCost s ≤ 1000*wordLength cap := by
  have w0 := wordLength_mono (show s.memory 0 ≤ cap by omega)
  have w36 := wordLength_mono (show s.memory 0+36 ≤ cap by omega)
  have w37 := wordLength_mono (show s.memory 0+37 ≤ cap by omega)
  have w39 := wordLength_mono hEC
  have wBP := wordLength_mono hBP
  have wBP0 := wordLength_mono (show s.memory (s.memory 0+37) ≤ cap by omega)
  have wD := wordLength_mono hD
  have wcount := wordLength_mono hcount
  have wsub := wordLength_mono (show s.memory (s.memory 0+39)-1 ≤ cap by omega)
  have w := wordLength_pos cap
  unfold affineLayerFooterCost
  omega


end Autoformalization.ReLUQuadrature
