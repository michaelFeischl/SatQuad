module

public import Autoformalization.ReLUQuadrature.MachinePowerFromRegister
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Actual computation and streamed emission of the quadrature denominator from source precision headers. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def denominatorSetup : Program := [.add 0 0 1,.literal 7 1,.add 0 0 7,.jump 5]

/-- The embedded input-reading instruction is skipped by the actual preceding jump. -/
def denominatorPrefix : Program := denominatorSetup++relocateProgram 4 powerEncodingPrefix

def denominatorSetupResult (frame : MachineState) : MachineState :=
  { (frame.write 0 (frame.memory 0+frame.memory 1+1)).write 7 1 with
    pc := 5
    elapsed := frame.elapsed+38+wordLength (frame.memory 0)+wordLength (frame.memory 1)+
      wordLength (frame.memory 0+frame.memory 1) }

theorem denominatorPrefix_length : denominatorPrefix.length=19 := rfl

/-- The exponent is computed by two real additions; no large power is put in a register. -/
theorem machineSteps_denominatorSetup (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hpc : frame.pc=0) (hh : frame.halted=false) :
    machineSteps (denominatorSetup++tail) oracle 4 frame=some (denominatorSetupResult frame) := by
  simp [machineSteps,machineStep,denominatorSetup,denominatorSetupResult,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,hpc,hh]
  constructor
  · funext a
    by_cases h0 : a=0 <;> by_cases h7 : a=7 <;> simp_all
  · omega

/-- Actual denominator emission uses both source headers and preserves all data streams except output. -/
theorem machineSteps_denominator (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hpc : frame.pc=0) (hh : frame.halted=false) :
    ∃ result,
      machineSteps (denominatorPrefix++tail) oracle (8*(frame.memory 0+frame.memory 1+1)+16) frame=some result ∧
      result.pc=19 ∧ result.halted=false ∧
      result.outputBits=frame.outputBits++encodeNat (2^(frame.memory 0+frame.memory 1+1)) ∧
      result.input=frame.input ∧ result.answer=frame.answer ∧ result.queryRev=frame.queryRev ∧
      result.queriesRev=frame.queriesRev ∧
      (∀ a, 4 ≤ a → a ≠ 7 → result.memory a=frame.memory a) ∧
      result.elapsed ≤ frame.elapsed+1000*(frame.memory 0+frame.memory 1+2)*
        wordLength (frame.memory 0+frame.memory 1+3) := by
  let e := frame.memory 0+frame.memory 1+1
  let prepared := denominatorSetupResult frame
  let localFrame : MachineState := {prepared with pc:=1,elapsed:=0}
  have he : localFrame.memory 0=e := by simp [localFrame,prepared,denominatorSetupResult,MachineState.write,e]
  have hr := machineSteps_powerRegister_from_state [] oracle localFrame rfl hh
  simp only [powerEncodingProgram,List.append_nil,he] at hr
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate denominatorSetup powerEncodingPrefix tail 4 rfl
    oracle (8*e+12) localFrame (powerRegisterResult localFrame e) hr prepared.elapsed
  have hentry : localFrame.relocate 4 prepared.elapsed=prepared := rfl
  rw [hentry] at hrel
  have hsetup : machineSteps (denominatorPrefix++tail) oracle 4 frame=some prepared := by
    simpa only [denominatorPrefix,List.append_assoc] using
      machineSteps_denominatorSetup (relocateProgram 4 powerEncodingPrefix++tail) oracle frame hpc hh
  let result := (powerRegisterResult localFrame e).relocate 4 elapsed
  obtain ⟨hpc',hh',hi,ha,hq,hist,ho,he',hm,ht⟩ := powerRegisterResult_frame localFrame e
  refine ⟨result,?_,?_,hh',?_,hi,ha,hq,hist,?_,?_⟩
  · rw [show 8*(frame.memory 0+frame.memory 1+1)+16=4+(8*e+12) by dsimp [e]; omega,
      machineSteps_add,hsetup,Option.bind_some]
    exact hrel
  · change 4+(powerRegisterResult localFrame e).pc=19
    rw [hpc']
  · exact ho
  · intro a ha h7
    change (powerRegisterResult localFrame e).memory a=frame.memory a
    rw [hm a ha]
    simp [localFrame,prepared,denominatorSetupResult,MachineState.write,h7,show a ≠ 0 by omega]
  · have hpower := powerRegisterCost_le e
    have hW := wordLength_pos (e+2)
    have h0 := wordLength_mono (show frame.memory 0 ≤ e+2 by dsimp [e]; omega)
    have h1 := wordLength_mono (show frame.memory 1 ≤ e+2 by dsimp [e]; omega)
    have hs := wordLength_mono (show frame.memory 0+frame.memory 1 ≤ e+2 by dsimp [e]; omega)
    change elapsed+0 ≤ prepared.elapsed+(0+powerRegisterCost e)+(8*e+12)*(3*wordLength 4) at hcost
    rw [show wordLength 4=3 from rfl] at hcost
    change elapsed ≤ frame.elapsed+1000*(e+1)*wordLength (e+2)
    dsimp only [prepared,denominatorSetupResult] at hcost
    have hepos : 0<e := by dsimp [e]; omega
    nlinarith only [hcost,hpower,hW,h0,h1,hs,hepos]

end Autoformalization.ReLUQuadrature
