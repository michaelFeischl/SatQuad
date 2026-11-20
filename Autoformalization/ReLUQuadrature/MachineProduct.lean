module

public import Autoformalization.ReLUQuadrature.MachineMultiply
public import Autoformalization.ReLUQuadrature.MachineBlockExecution
import Mathlib.Tactic.Linarith

/-! Multiplication from an actual caller frame, with executable accumulator initialization. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def productSetup : Program := [.literal 2 0,.literal 3 1]
def productPrefix : Program := productSetup++relocateProgram 2 multiplyPrefix

def productSetupResult (s : MachineState) : MachineState :=
  { (s.write 2 0).write 3 1 with pc:=2,elapsed:=s.elapsed+15 }

theorem productPrefix_length : productPrefix.length=9 := rfl

theorem machineSteps_productSetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (productSetup++tail) oracle 2 s=some (productSetupResult s) := by
  simp [machineSteps,machineStep,productSetup,productSetupResult,hp,hh,
    instructionCost,Instruction.immediates,wordLength,MachineState.write]

/-- Actual small-word multiplication uses initial registers0/1 and places their product in2. -/
theorem machineSteps_product (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    ∃ steps result,
      steps≤7*(s.memory 1).bits.length+3 ∧
      machineSteps (productPrefix++tail) oracle steps s=some result ∧
      result.pc=9 ∧ result.halted=false ∧ result.memory 2=s.memory 0*s.memory 1 ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      (∀ a, 5≤a → result.memory a=s.memory a) ∧
      result.elapsed≤s.elapsed+250*((s.memory 1).bits.length+1)*
        (wordLength (s.memory 0)+wordLength (s.memory 1)+2) := by
  let setup := productSetupResult s
  let localFrame : MachineState := {setup with pc:=0,elapsed:=0}
  have hentry : multiplyState localFrame 0 (s.memory 0) (s.memory 1) 0 (s.memory 4) 0=localFrame := by
    simp only [multiplyState,localFrame,setup,productSetupResult,MachineState.write]
    congr 1
    · funext a
      by_cases h0 : a=0 <;> by_cases h1 : a=1 <;> by_cases h2 : a=2 <;>
        by_cases h3 : a=3 <;> by_cases h4 : a=4 <;> simp_all
    · exact hh.symm
  obtain ⟨steps,r,hs,hr,hrp,hrh,hrone,hrprod,hri,hra,hro,hrq,hrhist,hrmem,hrcost⟩ :=
    machineSteps_multiply_spec [] oracle localFrame (s.memory 0) (s.memory 1) 0 (s.memory 4)
  change machineSteps (multiplyProgram []) oracle steps
    (multiplyState localFrame 0 (s.memory 0) (s.memory 1) 0 (s.memory 4) 0)=some r at hr
  rw [hentry] at hr
  simp only [multiplyProgram,List.append_nil] at hr
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate productSetup multiplyPrefix tail 2 rfl
    oracle steps localFrame r hr setup.elapsed
  have he : localFrame.relocate 2 setup.elapsed=setup := rfl
  rw [he] at hrel
  have hsetup : machineSteps (productPrefix++tail) oracle 2 s=some setup := by
    simpa only [productPrefix,List.append_assoc] using
      machineSteps_productSetup (relocateProgram 2 multiplyPrefix++tail) oracle s hp hh
  refine ⟨2+steps,r.relocate 2 elapsed,by omega,?_,?_,hrh,?_,hri,hra,hro,hrq,hrhist,?_,?_⟩
  · rw [machineSteps_add,hsetup,Option.bind_some]
    exact hrel
  · change 2+r.pc=9
    rw [hrp]
  · change r.memory 2=s.memory 0*s.memory 1
    simpa only [Nat.zero_add] using hrprod
  · intro a ha
    change r.memory a=s.memory a
    rw [hrmem a ha]
    simp [localFrame,setup,productSetupResult,MachineState.write,show a≠2 by omega,show a≠3 by omega]
  · change elapsed+0≤s.elapsed+15+r.elapsed+steps*(3*wordLength 2) at hcost
    change r.elapsed≤0+200*((s.memory 1).bits.length+1)*
      (wordLength (s.memory 0)+wordLength (s.memory 1)+wordLength 0+1) at hrcost
    rw [show wordLength 2=2 from rfl] at hcost
    rw [show wordLength 0=1 from rfl] at hrcost
    have h0 := wordLength_pos (s.memory 0)
    have h1 := wordLength_pos (s.memory 1)
    change elapsed≤_
    nlinarith only [hcost,hrcost,hs,h0,h1]

end Autoformalization.ReLUQuadrature
