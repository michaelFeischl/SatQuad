module

public import Autoformalization.ReLUQuadrature.MachineThresholdCompileRecords
public import Autoformalization.ReLUQuadrature.MachineRangeFill
public import Autoformalization.ReLUQuadrature.MachineNeuronTermsMemory

/-! The fixed threshold compiler, with actual metadata preparation and protected backend controls. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def thresholdRangeLoads : List (ℕ × ℕ) := [(4,1),(5,8),(6,0)]
def thresholdRangeSetup : Program := neuronLoadsProgram thresholdRangeLoads
def thresholdCompareSetup : Program := [.copy 4 5]++neuronLoadMetadata 7 1++[.add 5 18 7]
def thresholdFinishSaves : Program := [.copy 20 21,.copy 17 8]
def thresholdFinishLoads : List (ℕ × ℕ) := [(19,20),(1,1)]
def thresholdFinishCounts : Program := [.load 0 0,.copy 16 0,.add 16 16 1,.sub 18 17 16]
def thresholdFinish : Program := thresholdFinishSaves++neuronLoadsProgram thresholdFinishLoads++thresholdFinishCounts
def thresholdBeforeCompare : Program :=
  thresholdRangeSetup++relocateProgram 9 rangeFillPrefix++thresholdCompareSetup
def thresholdBeforeFinish : Program := thresholdBeforeCompare++relocateProgram 21 comparatorMachinePrefix
def thresholdCompilePrefix : Program := thresholdBeforeFinish++thresholdFinish

theorem thresholdRangeSetup_length : thresholdRangeSetup.length=9 := by
  rw [thresholdRangeSetup,neuronLoadsProgram_length]; rfl
theorem thresholdCompareSetup_length : thresholdCompareSetup.length=5 := rfl
theorem thresholdBeforeCompare_length : thresholdBeforeCompare.length=21 := by
  simp [thresholdBeforeCompare,thresholdRangeSetup_length,rangeFillPrefix_length,thresholdCompareSetup_length]
theorem thresholdBeforeFinish_length : thresholdBeforeFinish.length=238 := by
  simp [thresholdBeforeFinish,thresholdBeforeCompare_length,comparatorMachinePrefix_length]
theorem thresholdFinish_length : thresholdFinish.length=12 := by
  simp [thresholdFinish,thresholdFinishSaves,neuronLoadsProgram_length,thresholdFinishLoads,thresholdFinishCounts]
theorem thresholdCompilePrefix_length : thresholdCompilePrefix.length=250 := by
  simp [thresholdCompilePrefix,thresholdBeforeFinish_length,thresholdFinish_length]

def thresholdCompareCopyResult (s : MachineState) : MachineState :=
  {s.write 4 (s.memory 5) with
    pc:=17
    elapsed:=s.elapsed+18+wordLength (s.memory 5)}

theorem machineSteps_thresholdCompare_copy (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=16) (hp : s.pc=16) (hh : s.halted=false) :
    machineSteps (pre++[.copy 4 5]++tail) o 1 s=some (thresholdCompareCopyResult s) := by
  simp [machineSteps,machineStep,hp,hh,hlen,thresholdCompareCopyResult,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def thresholdCompareAddResult (s : MachineState) : MachineState :=
  {s.write 5 (s.memory 18+s.memory 7) with
    pc:=21
    elapsed:=s.elapsed+23+wordLength (s.memory 18)+wordLength (s.memory 7)}

theorem machineSteps_thresholdCompare_add (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=20) (hp : s.pc=20) (hh : s.halted=false) :
    machineSteps (pre++[.add 5 18 7]++tail) o 1 s=some (thresholdCompareAddResult s) := by
  simp [machineSteps,machineStep,hp,hh,hlen,thresholdCompareAddResult,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def thresholdFinishSavesResult (s : MachineState) : MachineState :=
  {(s.write 20 (s.memory 21)).write 17 (s.memory 8) with
    pc:=240
    elapsed:=s.elapsed+55+wordLength (s.memory 21)+wordLength (s.memory 8)}

theorem machineSteps_thresholdFinish_saves (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=238) (hp : s.pc=238) (hh : s.halted=false) :
    machineSteps (pre++thresholdFinishSaves++tail) o 2 s=some (thresholdFinishSavesResult s) := by
  simp [machineSteps,machineStep,hp,hh,hlen,thresholdFinishSaves,thresholdFinishSavesResult,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append]
  omega

def thresholdFinishCountsCost (E m k N : ℕ) : ℕ :=
  105+wordLength E+3*wordLength m+wordLength k+wordLength N+wordLength (m+k)

def thresholdFinishCountsResult (s : MachineState) (E m k N : ℕ) : MachineState :=
  {((s.write 0 m).write 16 (m+k)).write 18 (N-(m+k)) with
    pc:=250
    elapsed:=s.elapsed+thresholdFinishCountsCost E m k N}

theorem machineSteps_thresholdFinish_counts (pre tail : Program) (o : Oracle) (s : MachineState)
    (E m k N : ℕ) (hlen : pre.length=246) (hp : s.pc=246) (hh : s.halted=false)
    (h0 : s.memory 0=E) (hm : s.memory E=m) (h1 : s.memory 1=k) (h17 : s.memory 17=N) :
    machineSteps (pre++thresholdFinishCounts++tail) o 4 s=some (thresholdFinishCountsResult s E m k N) := by
  simp [machineSteps,machineStep,hp,hh,hlen,thresholdFinishCounts,thresholdFinishCountsResult,
    thresholdFinishCountsCost,h0,hm,h1,h17,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,List.getElem?_append]
  constructor
  · funext a
    by_cases h16 : a=16 <;> simp [h16]
  · omega

end Autoformalization.ReLUQuadrature
