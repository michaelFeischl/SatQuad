module

public import Autoformalization.ReLUQuadrature.MachineAffineLayerSteps
public import Autoformalization.ReLUQuadrature.MachineReluBatchSteps

/-! Literal network-layer traversal: whole affine, hidden ReLU, and actual next-record/scale updates. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Outer metadata52/53 survives both affine and ReLU callees. -/
def networkLayersPrepare : Program :=
  neuronStoreMetadata 15 52++neuronLoadMetadata 22 3++[.add 17 17 22]++
  neuronStoreMetadata 17 53++[.copy 13 11]++
  neuronLoadMetadata 15 9++neuronLoadMetadata 23 8++neuronLoadMetadata 30 16

def networkLayersRestore : Program :=
  neuronLoadMetadata 15 52++neuronLoadMetadata 17 53++[.jump 0]

def networkLayersBeforePrepare : Program := affineLayerPrefix++[.branchZero 9 1234]
def networkLayersBeforeRelu : Program := networkLayersBeforePrepare++networkLayersPrepare
def networkLayersBeforeRestore : Program := networkLayersBeforeRelu++relocateProgram 1166 reluBatchPrefix
/-- A fixed program; only actual canonical RAM tags choose hidden versus final output behavior. -/
def networkLayersPrefix : Program := networkLayersBeforeRestore++networkLayersRestore

theorem networkLayersPrepare_length : networkLayersPrepare.length=20 := rfl
theorem networkLayersRestore_length : networkLayersRestore.length=7 := rfl
theorem networkLayersBeforePrepare_length : networkLayersBeforePrepare.length=1146 := by
  simp [networkLayersBeforePrepare,affineLayerPrefix_length]
theorem networkLayersBeforeRelu_length : networkLayersBeforeRelu.length=1166 := by
  simp [networkLayersBeforeRelu,networkLayersBeforePrepare_length,networkLayersPrepare_length]
theorem networkLayersBeforeRestore_length : networkLayersBeforeRestore.length=1227 := by
  simp [networkLayersBeforeRestore,networkLayersBeforeRelu_length,reluBatchPrefix_length]
theorem networkLayersPrefix_length : networkLayersPrefix.length=1234 := by
  simp [networkLayersPrefix,networkLayersBeforeRestore_length,networkLayersRestore_length]

def networkLayersBranchResult (s : MachineState) : MachineState :=
  {s with pc:=if s.memory 9=0 then 1234 else 1146,elapsed:=s.elapsed+39+wordLength (s.memory 9)}

theorem machineSteps_networkLayers_branch (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1145) (hp : s.pc=1145) (hh : s.halted=false) :
    machineSteps (pre++[.branchZero 9 1234]++tail) o 1 s=some (networkLayersBranchResult s) := by
  by_cases hz : s.memory 9=0 <;>
    simp [networkLayersBranchResult,machineSteps,machineStep,hp,hh,hlen,hz,
      instructionCost,Instruction.immediates,wordLength]; omega

def networkLayersScaleResult (s : MachineState) : MachineState :=
  {s.write 17 (s.memory 17+s.memory 22) with
    pc:=1153,elapsed:=s.elapsed+39+wordLength (s.memory 17)+wordLength (s.memory 22)}

theorem machineSteps_networkLayers_scale (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1152) (hp : s.pc=1152) (hh : s.halted=false) :
    machineSteps (pre++[.add 17 17 22]++tail) o 1 s=some (networkLayersScaleResult s) := by
  simp [networkLayersScaleResult,machineSteps,machineStep,hp,hh,hlen,
    instructionCost,Instruction.immediates,wordLength,MachineState.write]
  omega

def networkLayersWidthResult (s : MachineState) : MachineState :=
  {s.write 13 (s.memory 11) with pc:=1157,elapsed:=s.elapsed+32+wordLength (s.memory 11)}

theorem machineSteps_networkLayers_width (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1156) (hp : s.pc=1156) (hh : s.halted=false) :
    machineSteps (pre++[.copy 13 11]++tail) o 1 s=some (networkLayersWidthResult s) := by
  simp [networkLayersWidthResult,machineSteps,machineStep,hp,hh,hlen,
    instructionCost,Instruction.immediates,wordLength,MachineState.write]
  omega

theorem machineSteps_networkLayers_repeat (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=1233) (hp : s.pc=1233) (hh : s.halted=false) :
    machineSteps (pre++[.jump 0]++tail) o 1 s=some {s with pc:=0,elapsed:=s.elapsed+25} := by
  simp [machineSteps,machineStep,hp,hh,hlen,instructionCost,Instruction.immediates,wordLength]

end Autoformalization.ReLUQuadrature
