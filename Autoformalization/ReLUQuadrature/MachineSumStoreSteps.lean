module

public import Autoformalization.ReLUQuadrature.MachineSumWords
public import Autoformalization.ReLUQuadrature.MachineCopyWords

/-! Actual sum-table selection followed by copying the resulting source word to a layer buffer. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def sumStoreCopySetup : Program := [.copy 4 20,.copy 5 23,.copy 6 3]
def sumStoreBeforeCopy : Program := sumWordsMachinePrefix++sumStoreCopySetup
def sumStorePrefix : Program := sumStoreBeforeCopy++relocateProgram 253 copyWordsPrefix

theorem sumStoreBeforeCopy_length : sumStoreBeforeCopy.length=253 := by
  simp [sumStoreBeforeCopy,sumWordsMachinePrefix_length,sumStoreCopySetup]
theorem sumStorePrefix_length : sumStorePrefix.length=261 := by
  simp [sumStorePrefix,sumStoreBeforeCopy_length,relocateProgram,copyWordsPrefix]

def sumStoreCopySetupResult (s : MachineState) : MachineState :=
  {((s.write 4 (s.memory 20)).write 5 (s.memory 23)).write 6 (s.memory 3) with
    pc:=253,elapsed:=s.elapsed+75+wordLength (s.memory 20)+wordLength (s.memory 23)+wordLength (s.memory 3)}

theorem machineSteps_sumStore_copySetup (pre tail : Program) (hlen : pre.length=250)
    (o : Oracle) (s : MachineState) (hp : s.pc=250) (hh : s.halted=false) :
    machineSteps (pre++sumStoreCopySetup++tail) o 3 s=some (sumStoreCopySetupResult s) := by
  simp [sumStoreCopySetup,sumStoreCopySetupResult,machineSteps,machineStep,hp,hh,hlen,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append]
  omega

theorem sumStoreCopySetup_memory (s : MachineState) (a : ℕ) (ha : a≠4) (hb : a≠5) (hc : a≠6) :
    (sumStoreCopySetupResult s).memory a=s.memory a := by
  simp [sumStoreCopySetupResult,MachineState.write,ha,hb,hc]

theorem sumWordsFinalTables_cases (n B T O : ℕ) :
    (sumWordsFinalTables n B T O).1=T ∨ (sumWordsFinalTables n B T O).1=O := by
  unfold sumWordsFinalTables
  split
  · exact Or.inl rfl
  · rcases sumWordsTables_cases n T O with h | h <;> simp [h]

end Autoformalization.ReLUQuadrature
