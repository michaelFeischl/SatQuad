module

public import Autoformalization.ReLUQuadrature.MachineClog
public import Autoformalization.ReLUQuadrature.MachineBitReferences
public import Autoformalization.ReLUQuadrature.MachineBlockExecution
public import Autoformalization.ReLUQuadrature.MagnitudeBitWords

/-! Actual preparation and length discovery for a canonical magnitude bit array. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def magnitudeLengthSetup : Program := [.copy 4 18,.literal 5 0,.literal 6 1]
def magnitudeBitsSetup : Program :=
  [.copy 13 5,.copy 15 30,.copy 4 13,.add 5 15 13,.copy 6 18,.literal 17 0,.literal 24 0]
def magnitudeBeforeBits : Program := magnitudeLengthSetup++relocateProgram 3 bitLengthInstructions++magnitudeBitsSetup
def magnitudeBitsPrefix : Program := magnitudeBeforeBits++relocateProgram 14 bitReferencesPrefix

theorem magnitudeBeforeBits_length : magnitudeBeforeBits.length=14 := by decide
theorem magnitudeBitsPrefix_length : magnitudeBitsPrefix.length=24 := by decide

def magnitudeLengthSetupResult (s : MachineState) : MachineState :=
  { ((s.write 4 (s.memory 18)).write 5 0).write 6 1 with
    pc:=3,elapsed:=s.elapsed+31+wordLength (s.memory 18) }

theorem machineSteps_magnitudeLength_setup (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (magnitudeBitsPrefix++tail) o 3 s=some (magnitudeLengthSetupResult s) := by
  simp [magnitudeBitsPrefix,magnitudeBeforeBits,magnitudeLengthSetup,magnitudeLengthSetupResult,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def magnitudeBitsSetupCost (s : MachineState) : ℕ :=
  123+3*wordLength (s.memory 5)+2*wordLength (s.memory 30)+wordLength (s.memory 18)
def magnitudeBitsSetupResult (s : MachineState) : MachineState :=
  { ((((((s.write 13 (s.memory 5)).write 15 (s.memory 30)).write 4 (s.memory 5)).write
      5 (s.memory 30+s.memory 5)).write 6 (s.memory 18)).write 17 0).write 24 0 with
    pc:=14,elapsed:=s.elapsed+magnitudeBitsSetupCost s }

theorem machineSteps_magnitudeBits_setup (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=7) (hh : s.halted=false) :
    machineSteps (magnitudeBitsPrefix++tail) o 7 s=some (magnitudeBitsSetupResult s) := by
  simp [magnitudeBitsPrefix,magnitudeBeforeBits,magnitudeLengthSetup,magnitudeBitsSetup,
    bitLengthInstructions,relocateProgram,Instruction.relocate,magnitudeBitsSetupCost,magnitudeBitsSetupResult,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

/-- The actual original magnitude is copied and scanned; no magnitude/address-cap hypothesis is needed. -/
theorem machineSteps_magnitude_length (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    ∃ t, machineSteps (magnitudeBitsPrefix++tail) o (4*(s.memory 18).bits.length+4) s=some t ∧
      t.pc=7 ∧ t.halted=false ∧ t.memory 5=(s.memory 18).bits.length ∧
      (∀ a, a≠4 → a≠5 → a≠6 → t.memory a=s.memory a) ∧
      t.input=s.input ∧ t.answer=s.answer ∧ t.outputRev=s.outputRev ∧
      t.queryRev=s.queryRev ∧ t.queriesRev=s.queriesRev ∧
      t.elapsed ≤ s.elapsed+200*wordLength (s.memory 18)^2 := by
  let setup := magnitudeLengthSetupResult s
  let localFrame := {setup with pc:=0}
  have hentry : bitLengthState localFrame (s.memory 18) 0 localFrame.elapsed=localFrame := by
    simp only [bitLengthState,localFrame,setup,magnitudeLengthSetupResult,MachineState.write]
    congr 1
    · funext a
      by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> simp_all
    · exact hh.symm
  obtain ⟨e,hr,hcost⟩ := machineSteps_clog_succ [] o localFrame (s.memory 18)
  rw [hentry] at hr
  simp only [List.append_nil,clog_succ_eq_bits_length] at hr
  let result := {bitLengthState localFrame 0 (s.memory 18).bits.length e with pc:=4}
  change machineSteps bitLengthInstructions o (4*(s.memory 18).bits.length+1) localFrame=some result at hr
  obtain ⟨elapsed,hrel,hrelCost⟩ := machineSteps_relocate magnitudeLengthSetup bitLengthInstructions
    (magnitudeBitsSetup++relocateProgram 14 bitReferencesPrefix++tail) 3 rfl o
    (4*(s.memory 18).bits.length+1) localFrame result hr setup.elapsed
  have he : localFrame.relocate 3 setup.elapsed=setup := rfl
  rw [he] at hrel
  have hrel' : machineSteps (magnitudeBitsPrefix++tail) o (4*(s.memory 18).bits.length+1) setup=
      some (result.relocate 3 elapsed) := by
    simpa only [magnitudeBitsPrefix,magnitudeBeforeBits,List.append_assoc] using hrel
  refine ⟨result.relocate 3 elapsed,?_,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · rw [show 4*(s.memory 18).bits.length+4=3+(4*(s.memory 18).bits.length+1) by omega,
      machineSteps_add,machineSteps_magnitudeLength_setup tail o s hp hh,Option.bind_some]
    exact hrel'
  · intro a h4 h5 h6
    simp [result,bitLengthState,MachineState.relocate,localFrame,setup,magnitudeLengthSetupResult,
      MachineState.write,h4,h5,h6]
  · have hb := bits_length_le_wordLength_of_le (Nat.le_refl (s.memory 18))
    have hw := wordLength_pos (s.memory 18)
    change elapsed+setup.elapsed ≤ setup.elapsed+e+(4*(s.memory 18).bits.length+1)*(3*wordLength 3) at hrelCost
    change e ≤ setup.elapsed+118*wordLength (s.memory 18)^2 at hcost
    rw [show wordLength 3=2 from rfl] at hrelCost
    change elapsed ≤ _
    dsimp only [setup,magnitudeLengthSetupResult] at hrelCost hcost
    nlinarith only [hrelCost,hcost,hb,hw]

end Autoformalization.ReLUQuadrature
