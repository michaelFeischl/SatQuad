module

public import Autoformalization.ReLUQuadrature.MachineChosenPrecisionSteps
import Mathlib.Tactic.Linarith

/-! Actual prescribed precision from the previously computed architecture product. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Execute R-1, its ceiling-log loop, and the two actual additions to the precision header. -/
theorem machineSteps_chosenPrecision (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (hR : 0<s.memory 21) :
    ∃ result,
      machineSteps (chosenPrecisionPrefix++tail) oracle (4*Nat.clog 2 (s.memory 21)+6) s=some result ∧
      result.pc=9 ∧ result.halted=false ∧ result.memory 0=s.memory 1+1+Nat.clog 2 (s.memory 21) ∧
      (∀ a, a≠0 → a≠4 → a≠5 → a≠6 → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+300*(wordLength (s.memory 21)^2+wordLength (s.memory 1+1)) := by
  let R := s.memory 21
  let setup := chosenPrecisionSetupResult s
  let localFrame : MachineState := {setup with pc:=0,elapsed:=0}
  have hentry : bitLengthState localFrame (R-1) 0 0=localFrame := by
    simp only [bitLengthState,localFrame,setup,chosenPrecisionSetupResult,MachineState.write,R]
    congr 1
    · funext a
      by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> simp_all
    · exact hh.symm
  have hRsub : R-1+1=R := by dsimp [R]; omega
  obtain ⟨e,hbody,hbodyCost⟩ := machineSteps_clog_succ [] oracle localFrame (R-1)
  change machineSteps (bitLengthInstructions++[]) oracle (4*Nat.clog 2 (R-1+1)+1)
    (bitLengthState localFrame (R-1) 0 0)=_ at hbody
  rw [hentry,hRsub,List.append_nil] at hbody
  let localResult := {bitLengthState localFrame 0 (Nat.clog 2 R) e with pc:=4}
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate chosenPrecisionSetup bitLengthInstructions
    (chosenPrecisionFinish++tail) 3 rfl oracle (4*Nat.clog 2 R+1) localFrame localResult hbody setup.elapsed
  have he : localFrame.relocate 3 setup.elapsed=setup := rfl
  rw [he] at hrel
  have hprogram : chosenPrecisionSetup++relocateProgram 3 bitLengthInstructions++(chosenPrecisionFinish++tail)=
      chosenPrecisionPrefix++tail := by simp only [chosenPrecisionPrefix,List.append_assoc]
  rw [hprogram] at hrel
  let before := localResult.relocate 3 elapsed
  have hfinish := machineSteps_chosenPrecisionFinish tail oracle before rfl rfl rfl
  refine ⟨chosenPrecisionFinishResult before,?_,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · rw [show 4*Nat.clog 2 (s.memory 21)+6=3+((4*Nat.clog 2 R+1)+2) by dsimp [R]; omega,
      machineSteps_add,machineSteps_chosenPrecisionSetup tail oracle s hp hh,Option.bind_some,
      machineSteps_add,hrel,Option.bind_some]
    exact hfinish
  · simp [chosenPrecisionFinishResult,before,localResult,bitLengthState,localFrame,setup,
      chosenPrecisionSetupResult,MachineState.relocate,MachineState.write,R]
  · intro a h0 h4 h5 h6
    simp [chosenPrecisionFinishResult,before,localResult,bitLengthState,localFrame,setup,
      chosenPrecisionSetupResult,MachineState.relocate,MachineState.write,h0,h4,h5,h6]
  · have hwm := wordLength_mono (Nat.sub_le R 1)
    have hsq := Nat.mul_le_mul hwm hwm
    have hlog : Nat.clog 2 R≤wordLength R :=
      Nat.clog_le_of_le_pow (Nat.le_of_lt (show R<2^wordLength R from Nat.lt_log2_self))
    have hlogR : Nat.clog 2 R≤R := by
      apply Nat.clog_le_of_le_pow
      exact Nat.le_of_lt R.lt_two_pow_self
    have hwl := wordLength_mono hlogR
    have hwk := wordLength_mono (Nat.le_succ (s.memory 1))
    have hw := wordLength_pos R
    have hWsq : wordLength R≤wordLength R^2 := by
      simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left (wordLength R) hw
    change elapsed+0≤s.elapsed+35+wordLength R+e+(4*Nat.clog 2 R+1)*(3*wordLength 3) at hcost
    change e≤0+118*wordLength (R-1)^2 at hbodyCost
    rw [show wordLength 3=2 from rfl] at hcost
    have hmem1 : before.memory 1=s.memory 1 := by
      simp [before,localResult,bitLengthState,localFrame,setup,chosenPrecisionSetupResult,
        MachineState.relocate,MachineState.write]
    have hmem5 : before.memory 5=Nat.clog 2 R := rfl
    change elapsed+30+wordLength (before.memory 1)+wordLength (before.memory 1+1)+wordLength (before.memory 5)≤_
    rw [hmem1,hmem5]
    change elapsed+30+wordLength (s.memory 1)+wordLength (s.memory 1+1)+wordLength (Nat.clog 2 R)≤
      s.elapsed+300*(wordLength R^2+wordLength (s.memory 1+1))
    nlinarith only [hcost,hbodyCost,hsq,hlog,hwl,hwk,hw,hWsq]

/-- The source product and requested k discharge the complete actual precision-computation budget. -/
theorem machineSteps_chosenPrecision_network (tail : Program) (oracle : Oracle) (s : MachineState)
    (Φ : Network) (k : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (hk : s.memory 1=k) (hR : s.memory 21=Φ.R) :
    ∃ steps result,
      steps≤8*Φ.S (Φ.chosenPrecision k) ∧
      machineSteps (chosenPrecisionPrefix++tail) oracle steps s=some result ∧
      result.pc=9 ∧ result.halted=false ∧ result.memory 0=Φ.chosenPrecision k ∧
      (∀ a, a≠0 → a≠4 → a≠5 → a≠6 → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+900*Φ.S (Φ.chosenPrecision k) := by
  obtain ⟨r,hr,hrp,hrh,hrm,hrmem,hri,hra,hro,hrq,hrhist,hrcost⟩ :=
    machineSteps_chosenPrecision tail oracle s hp hh (by rw [hR]; exact Φ.R_pos)
  rw [hR] at hr
  rw [hk,hR] at hrm hrcost
  have hs := (Φ.m_add_two_le_B (Φ.chosenPrecision k)).trans (Φ.B_le_S (Φ.chosenPrecision k))
  have hchosen : Φ.chosenPrecision k=k+1+Nat.clog 2 Φ.R := rfl
  have hw : wordLength (k+1)≤Φ.S (Φ.chosenPrecision k) := by
    have h := Nat.log2_le_self (k+1)
    unfold wordLength
    omega
  have hsq := Φ.R_wordLength_sq_le_scale (Φ.chosenPrecision k)
  have hlog : Nat.clog 2 Φ.R≤Φ.S (Φ.chosenPrecision k) := by
    omega
  refine ⟨4*Nat.clog 2 Φ.R+6,r,by omega,hr,hrp,hrh,hrm,hrmem,hri,hra,hro,hrq,hrhist,?_⟩
  omega

end Autoformalization.ReLUQuadrature
