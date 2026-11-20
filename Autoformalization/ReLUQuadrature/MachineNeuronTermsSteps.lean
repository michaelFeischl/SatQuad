module

public import Autoformalization.ReLUQuadrature.MachineSignedMultiplier
public import Autoformalization.ReLUQuadrature.MachineSignedConstant
public import Autoformalization.ReLUQuadrature.MachineCopyWords

/-! Literal metadata accesses and fixed code layout for one source neuron's term batch. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Register0 is the persistent metadata base; register16 is a temporary address. -/
def neuronLoadMetadata (dst offset : ℕ) : Program :=
  [.literal 16 offset,.add 16 0 16,.load dst 16]
def neuronStoreMetadata (src offset : ℕ) : Program :=
  [.literal 16 offset,.add 16 0 16,.store 16 src]

def neuronLoadMetadataCost (s : MachineState) (dst offset : ℕ) : ℕ :=
  34+3*wordLength offset+wordLength (s.memory 0)+wordLength dst+
    wordLength (s.memory 0+offset)+wordLength (s.memory (s.memory 0+offset))
def neuronStoreMetadataCost (s : MachineState) (src offset : ℕ) : ℕ :=
  34+3*wordLength offset+wordLength (s.memory 0)+wordLength src+
    wordLength (s.memory 0+offset)+wordLength (s.memory src)

def neuronLoadMetadataResult (s : MachineState) (dst offset : ℕ) : MachineState :=
  { (s.write 16 (s.memory 0+offset)).write dst (s.memory (s.memory 0+offset)) with
    pc:=3,elapsed:=s.elapsed+neuronLoadMetadataCost s dst offset }
def neuronStoreMetadataResult (s : MachineState) (src offset : ℕ) : MachineState :=
  { (s.write 16 (s.memory 0+offset)).write (s.memory 0+offset) (s.memory src) with
    pc:=3,elapsed:=s.elapsed+neuronStoreMetadataCost s src offset }

theorem machineSteps_neuronLoadMetadata (tail : Program) (o : Oracle) (s : MachineState)
    (dst offset : ℕ) (hp : s.pc=0) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (neuronLoadMetadata dst offset++tail) o 3 s=some (neuronLoadMetadataResult s dst offset) := by
  have haddr : s.memory 0+offset≠16 := by omega
  simp [neuronLoadMetadata,neuronLoadMetadataResult,neuronLoadMetadataCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,haddr]
  constructor
  · funext a
    by_cases ha : a=16 <;> simp [ha]
  · omega

theorem machineSteps_neuronStoreMetadata (tail : Program) (o : Oracle) (s : MachineState)
    (src offset : ℕ) (hp : s.pc=0) (hh : s.halted=false) (hs : src≠16) :
    machineSteps (neuronStoreMetadata src offset++tail) o 3 s=some (neuronStoreMetadataResult s src offset) := by
  simp [neuronStoreMetadata,neuronStoreMetadataResult,neuronStoreMetadataCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,hs]
  constructor
  · funext a
    by_cases ha : a=16 <;> simp [ha]
  · omega

theorem relocate_neuronLoadMetadata (pc dst offset : ℕ) :
    relocateProgram pc (neuronLoadMetadata dst offset)=neuronLoadMetadata dst offset := rfl
theorem relocate_neuronStoreMetadata (pc src offset : ℕ) :
    relocateProgram pc (neuronStoreMetadata src offset)=neuronStoreMetadata src offset := rfl

/-- Actual three-instruction metadata load at its true enclosing program counter. -/
theorem machineSteps_neuronLoadMetadata_at (pre tail : Program) (o : Oracle) (s : MachineState)
    (pc dst offset : ℕ) (hlen : pre.length=pc) (hp : s.pc=pc) (hh : s.halted=false)
    (hE : 32 ≤ s.memory 0) :
    ∃ elapsed, machineSteps (pre++neuronLoadMetadata dst offset++tail) o 3 s=
      some {neuronLoadMetadataResult s dst offset with pc:=pc+3,elapsed:=elapsed} ∧
      elapsed ≤ s.elapsed+neuronLoadMetadataCost s dst offset+9*wordLength pc := by
  let localFrame := {s with pc:=0,elapsed:=0}
  let result := neuronLoadMetadataResult localFrame dst offset
  have hr := machineSteps_neuronLoadMetadata [] o localFrame dst offset rfl hh hE
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate pre (neuronLoadMetadata dst offset) tail pc hlen
    o 3 localFrame result hr s.elapsed
  have hentry : localFrame.relocate pc s.elapsed=s := by
    change {s with pc:=pc}=s
    rw [← hp]
  rw [hentry,relocate_neuronLoadMetadata] at hrel
  refine ⟨elapsed,hrel,?_⟩
  change elapsed+0 ≤ s.elapsed+(0+neuronLoadMetadataCost s dst offset)+3*(3*wordLength pc) at hcost
  omega

/-- Actual three-instruction metadata store; no free saving of loop controls. -/
theorem machineSteps_neuronStoreMetadata_at (pre tail : Program) (o : Oracle) (s : MachineState)
    (pc src offset : ℕ) (hlen : pre.length=pc) (hp : s.pc=pc) (hh : s.halted=false) (hs : src≠16) :
    ∃ elapsed, machineSteps (pre++neuronStoreMetadata src offset++tail) o 3 s=
      some {neuronStoreMetadataResult s src offset with pc:=pc+3,elapsed:=elapsed} ∧
      elapsed ≤ s.elapsed+neuronStoreMetadataCost s src offset+9*wordLength pc := by
  let localFrame := {s with pc:=0,elapsed:=0}
  let result := neuronStoreMetadataResult localFrame src offset
  have hr := machineSteps_neuronStoreMetadata [] o localFrame src offset rfl hh hs
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate pre (neuronStoreMetadata src offset) tail pc hlen
    o 3 localFrame result hr s.elapsed
  have hentry : localFrame.relocate pc s.elapsed=s := by
    change {s with pc:=pc}=s
    rw [← hp]
  rw [hentry,relocate_neuronStoreMetadata] at hrel
  refine ⟨elapsed,hrel,?_⟩
  change elapsed+0 ≤ s.elapsed+(0+neuronStoreMetadataCost s src offset)+3*(3*wordLength pc) at hcost
  omega

theorem neuronLoadMetadataCost_le (s : MachineState) (dst offset cap : ℕ)
    (hd : dst ≤ cap) (haddr : s.memory 0+offset ≤ cap) (hval : s.memory (s.memory 0+offset) ≤ cap) :
    neuronLoadMetadataCost s dst offset ≤ 41*wordLength cap := by
  have hdW := wordLength_mono hd
  have haddrW := wordLength_mono haddr
  have hoffW := wordLength_mono (show offset ≤ cap by omega)
  have hEW := wordLength_mono (show s.memory 0 ≤ cap by omega)
  have hvalW := wordLength_mono hval
  have hW := wordLength_pos cap
  unfold neuronLoadMetadataCost
  omega

theorem neuronStoreMetadataCost_le (s : MachineState) (src offset cap : ℕ)
    (hs : src ≤ cap) (haddr : s.memory 0+offset ≤ cap) (hval : s.memory src ≤ cap) :
    neuronStoreMetadataCost s src offset ≤ 41*wordLength cap := by
  have hsW := wordLength_mono hs
  have haddrW := wordLength_mono haddr
  have hoffW := wordLength_mono (show offset ≤ cap by omega)
  have hEW := wordLength_mono (show s.memory 0 ≤ cap by omega)
  have hvalW := wordLength_mono hval
  have hW := wordLength_pos cap
  unfold neuronStoreMetadataCost
  omega

def neuronTermsHeader : Program :=
  neuronStoreMetadata 1 40++neuronStoreMetadata 2 41++neuronStoreMetadata 3 42++
  neuronStoreMetadata 10 43++neuronStoreMetadata 13 44++neuronStoreMetadata 19 45++
  neuronStoreMetadata 14 47++neuronStoreMetadata 17 48++neuronStoreMetadata 19 49++neuronStoreMetadata 10 50++
  neuronLoadMetadata 23 10++[.add 15 23 20]++neuronStoreMetadata 15 46++
  [.load 24 14,.literal 16 1,.add 16 14 16,.load 25 16,.copy 22 17]
def neuronTermsLoopTest : Program := neuronLoadMetadata 13 43++[.branchZero 13 720]
def neuronTermsProductSetup : Program :=
  neuronLoadMetadata 1 44++neuronLoadMetadata 19 45++neuronLoadMetadata 23 11++
  neuronLoadMetadata 31 12++neuronLoadMetadata 2 13++neuronLoadMetadata 3 14++neuronLoadMetadata 30 19
def neuronTermsCopySetup : Program := [.copy 4 20,.copy 5 23]++neuronLoadMetadata 6 46
def neuronTermsFooter : Program :=
  neuronLoadMetadata 13 43++[.literal 22 1,.sub 13 13 22]++neuronStoreMetadata 13 43++
  neuronLoadMetadata 13 44++[.literal 22 2,.add 13 13 22]++neuronStoreMetadata 13 44++
  neuronLoadMetadata 13 45++[.add 13 13 20]++neuronStoreMetadata 13 45++
  neuronStoreMetadata 6 46++[.jump 102]
def neuronTermsRestore : Program :=
  neuronLoadMetadata 1 40++neuronLoadMetadata 2 41++neuronLoadMetadata 3 42++neuronLoadMetadata 10 50++
  neuronLoadMetadata 13 44++neuronLoadMetadata 14 47++neuronLoadMetadata 17 48++neuronLoadMetadata 19 49

def neuronTermsBeforeLoop : Program := neuronTermsHeader++relocateProgram 42 signedConstantPrefix
def neuronTermsBeforeProduct : Program := neuronTermsBeforeLoop++neuronTermsLoopTest++neuronTermsProductSetup
def neuronTermsBeforeCopy : Program :=
  neuronTermsBeforeProduct++relocateProgram 127 signedMultiplierPrefix++neuronTermsCopySetup
def neuronTermsBeforeFooter : Program := neuronTermsBeforeCopy++relocateProgram 685 copyWordsPrefix
def neuronTermsBeforeRestore : Program := neuronTermsBeforeFooter++neuronTermsFooter
/-- Fixed code independent of source widths, coefficients, row index and network. -/
def neuronTermsPrefix : Program := neuronTermsBeforeRestore++neuronTermsRestore

theorem neuronTermsHeader_length : neuronTermsHeader.length=42 := by decide
theorem neuronTermsLoopTest_length : neuronTermsLoopTest.length=4 := by decide
theorem neuronTermsProductSetup_length : neuronTermsProductSetup.length=21 := by decide
theorem neuronTermsCopySetup_length : neuronTermsCopySetup.length=5 := by decide
theorem neuronTermsFooter_length : neuronTermsFooter.length=27 := by decide
theorem neuronTermsRestore_length : neuronTermsRestore.length=24 := by decide
theorem neuronTermsBeforeLoop_length : neuronTermsBeforeLoop.length=102 := by
  simp [neuronTermsBeforeLoop,neuronTermsHeader_length,signedConstantPrefix_length]
theorem neuronTermsBeforeProduct_length : neuronTermsBeforeProduct.length=127 := by
  simp [neuronTermsBeforeProduct,neuronTermsBeforeLoop_length,neuronTermsLoopTest_length,neuronTermsProductSetup_length]
theorem neuronTermsBeforeCopy_length : neuronTermsBeforeCopy.length=685 := by
  simp [neuronTermsBeforeCopy,neuronTermsBeforeProduct_length,signedMultiplierPrefix_length,neuronTermsCopySetup_length]
theorem neuronTermsBeforeFooter_length : neuronTermsBeforeFooter.length=693 := by
  simp [neuronTermsBeforeFooter,neuronTermsBeforeCopy_length,copyWordsPrefix]
theorem neuronTermsBeforeRestore_length : neuronTermsBeforeRestore.length=720 := by
  simp [neuronTermsBeforeRestore,neuronTermsBeforeFooter_length,neuronTermsFooter_length]
theorem neuronTermsPrefix_length : neuronTermsPrefix.length=744 := by
  simp [neuronTermsPrefix,neuronTermsBeforeRestore_length,neuronTermsRestore_length]

end Autoformalization.ReLUQuadrature
