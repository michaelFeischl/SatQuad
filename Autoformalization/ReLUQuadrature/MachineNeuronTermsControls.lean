module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsBias
public import Autoformalization.ReLUQuadrature.LayerGateRecords

/-! Actual coefficient-loop controls, call preparation and source term emission. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def neuronTermsTestCost (s : MachineState) : ℕ :=
  119+wordLength (s.memory 0)+wordLength (s.memory 0+43)+2*wordLength (s.memory (s.memory 0+43))
def neuronTermsTestResult (s : MachineState) : MachineState :=
  {(s.write 16 (s.memory 0+43)).write 13 (s.memory (s.memory 0+43)) with
    pc:=if s.memory (s.memory 0+43)=0 then 720 else 106,
    elapsed:=s.elapsed+neuronTermsTestCost s}

theorem machineSteps_neuronTerms_test (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=102) (hp : s.pc=102) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++neuronTermsLoopTest++tail) o 4 s=some (neuronTermsTestResult s) := by
  have ha : s.memory 0+43≠16 := by omega
  by_cases hz : s.memory (s.memory 0+43)=0 <;>
    simp [neuronTermsLoopTest,neuronLoadMetadata,neuronTermsTestResult,neuronTermsTestCost,
      machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
      wordLength,List.getElem?_append,ha,hz]
  all_goals
    constructor
    · funext a
      by_cases h16 : a=16 <;> simp [h16]
    · omega

def neuronTermsProductPairs : List (ℕ × ℕ) :=
  [(1,44),(19,45),(23,11),(31,12),(2,13),(3,14),(30,19)]
def neuronTermsRestorePairs : List (ℕ × ℕ) :=
  [(1,40),(2,41),(3,42),(10,50),(13,44),(14,47),(17,48),(19,49)]
theorem neuronTermsProductSetup_eq : neuronTermsProductSetup=neuronLoadsProgram neuronTermsProductPairs := by
  simp [neuronTermsProductSetup,neuronLoadsProgram,neuronTermsProductPairs,List.append_assoc]
theorem neuronTermsRestore_eq : neuronTermsRestore=neuronLoadsProgram neuronTermsRestorePairs := by
  simp [neuronTermsRestore,neuronLoadsProgram,neuronTermsRestorePairs,List.append_assoc]
theorem neuronTermsProductPairs_valid : ∀ p∈neuronTermsProductPairs, p.1<32 ∧ p.1≠0 ∧ p.1≠16 := by decide
theorem neuronTermsProductPairs_distinct : neuronTermsProductPairs.Pairwise (fun a b => a.1≠b.1) := by decide
theorem neuronTermsRestorePairs_valid : ∀ p∈neuronTermsRestorePairs, p.1<32 ∧ p.1≠0 ∧ p.1≠16 := by decide
theorem neuronTermsRestorePairs_distinct : neuronTermsRestorePairs.Pairwise (fun a b => a.1≠b.1) := by decide

def neuronTermsCopyPrepareCost (s : MachineState) : ℕ :=
  166+wordLength (s.memory 20)+wordLength (s.memory 23)+wordLength (s.memory 0)+
    wordLength (s.memory 0+46)+wordLength (s.memory (s.memory 0+46))
def neuronTermsCopyPrepareResult (s : MachineState) : MachineState :=
  {(((s.write 4 (s.memory 20)).write 5 (s.memory 23)).write 16 (s.memory 0+46)).write
    6 (s.memory (s.memory 0+46)) with pc:=685,elapsed:=s.elapsed+neuronTermsCopyPrepareCost s}

theorem machineSteps_neuronTerms_copy_prepare (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=680) (hp : s.pc=680) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++neuronTermsCopySetup++tail) o 5 s=some (neuronTermsCopyPrepareResult s) := by
  have h4 : s.memory 0+46≠4 := by omega
  have h5 : s.memory 0+46≠5 := by omega
  have h16 : s.memory 0+46≠16 := by omega
  simp [neuronTermsCopySetup,neuronLoadMetadata,neuronTermsCopyPrepareResult,neuronTermsCopyPrepareCost,
    machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append,h4,h5,h16]
  constructor
  · funext a
    by_cases ha : a=16 <;> simp [ha]
  · omega

def neuronCountUpdate : Program :=
  neuronLoadMetadata 13 43++[.literal 22 1,.sub 13 13 22]++neuronStoreMetadata 13 43
def neuronParameterUpdate : Program :=
  neuronLoadMetadata 13 44++[.literal 22 2,.add 13 13 22]++neuronStoreMetadata 13 44
def neuronInputUpdate : Program :=
  neuronLoadMetadata 13 45++[.add 13 13 20]++neuronStoreMetadata 13 45

def neuronCountUpdateCost (s : MachineState) : ℕ :=
  278+2*wordLength (s.memory 0)+2*wordLength (s.memory 0+43)+
    2*wordLength (s.memory (s.memory 0+43))+wordLength (s.memory (s.memory 0+43)-1)
def neuronCountUpdateResult (s : MachineState) : MachineState :=
  {(((s.write 16 (s.memory 0+43)).write 13 (s.memory (s.memory 0+43)-1)).write 22 1).write
    (s.memory 0+43) (s.memory (s.memory 0+43)-1) with pc:=701,elapsed:=s.elapsed+neuronCountUpdateCost s}

theorem machineSteps_neuronTerms_count_update (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=693) (hp : s.pc=693) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++neuronCountUpdate++tail) o 8 s=some (neuronCountUpdateResult s) := by
  have ha : s.memory 0+43≠16 := by omega
  simp [neuronCountUpdate,neuronLoadMetadata,neuronStoreMetadata,neuronCountUpdateResult,neuronCountUpdateCost,
    machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append,ha]
  constructor
  · funext a
    by_cases h16 : a=16 <;> by_cases h13 : a=13 <;> by_cases h22 : a=22 <;> simp [h16,h13,h22]
  · omega

def neuronParameterUpdateCost (s : MachineState) : ℕ :=
  281+2*wordLength (s.memory 0)+2*wordLength (s.memory 0+44)+
    2*wordLength (s.memory (s.memory 0+44))+wordLength (s.memory (s.memory 0+44)+2)
def neuronParameterUpdateResult (s : MachineState) : MachineState :=
  {(((s.write 16 (s.memory 0+44)).write 13 (s.memory (s.memory 0+44)+2)).write 22 2).write
    (s.memory 0+44) (s.memory (s.memory 0+44)+2) with pc:=709,elapsed:=s.elapsed+neuronParameterUpdateCost s}

theorem machineSteps_neuronTerms_parameter_update (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=701) (hp : s.pc=701) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++neuronParameterUpdate++tail) o 8 s=some (neuronParameterUpdateResult s) := by
  have ha : s.memory 0+44≠16 := by omega
  simp [neuronParameterUpdate,neuronLoadMetadata,neuronStoreMetadata,neuronParameterUpdateResult,neuronParameterUpdateCost,
    machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append,ha]
  constructor
  · funext a
    by_cases h16 : a=16 <;> by_cases h13 : a=13 <;> by_cases h22 : a=22 <;> simp [h16,h13,h22]
  · omega

def neuronInputUpdateCost (s : MachineState) : ℕ :=
  249+2*wordLength (s.memory 0)+2*wordLength (s.memory 0+45)+
    2*wordLength (s.memory (s.memory 0+45))+wordLength (s.memory 20)+
    wordLength (s.memory (s.memory 0+45)+s.memory 20)
def neuronInputUpdateResult (s : MachineState) : MachineState :=
  {((s.write 16 (s.memory 0+45)).write 13 (s.memory (s.memory 0+45)+s.memory 20)).write
    (s.memory 0+45) (s.memory (s.memory 0+45)+s.memory 20) with pc:=716,elapsed:=s.elapsed+neuronInputUpdateCost s}

theorem machineSteps_neuronTerms_input_update (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=709) (hp : s.pc=709) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++neuronInputUpdate++tail) o 7 s=some (neuronInputUpdateResult s) := by
  have ha : s.memory 0+45≠16 := by omega
  simp [neuronInputUpdate,neuronLoadMetadata,neuronStoreMetadata,neuronInputUpdateResult,neuronInputUpdateCost,
    machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append,ha]
  constructor
  · funext a
    by_cases h16 : a=16 <;> by_cases h13 : a=13 <;> simp [h16,h13]
  · omega

end Autoformalization.ReLUQuadrature
