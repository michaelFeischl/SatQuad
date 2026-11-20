module

public import Autoformalization.ReLUQuadrature.ProblemParser
import Mathlib.Tactic.Linarith

/-! Actual prescribed-input parsing reads k and parameters, leaving m to be computed later. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def prescribedHeaderInstructions : Program := [.readNatInput 1,.readNatInput 2,.readNatInput 3]

def prescribedHeaderCost (k p f : ℕ) : ℕ :=
  20+2*(k.bits.length+p.bits.length+f.bits.length)+wordLength k+wordLength p+wordLength f

def prescribedHeaderResult (Φ : Network) (k : ℕ) : MachineState :=
  { (((initialState []).write 1 k).write 2 Φ.p).write 3 Φ.f.val with
    pc:=3
    input:=Φ.layers.encode
    elapsed:=prescribedHeaderCost k Φ.p Φ.f.val }

theorem machineSteps_prescribedHeader (tail : Program) (oracle : Oracle) (Φ : Network) (k : ℕ) :
    machineSteps (prescribedHeaderInstructions++tail) oracle 3
      (initialState (prescribedProblemEncoding Φ k))=some (prescribedHeaderResult Φ k) := by
  simp [prescribedHeaderInstructions,prescribedHeaderResult,prescribedHeaderCost,
    prescribedProblemEncoding,Network.encode,initialState,machineSteps,machineStep,
    MachineState.write,instructionCost,Instruction.immediates,machineReadCost,wordLength,List.append_assoc]
  omega

theorem prescribedHeaderCost_le (k p f N : ℕ) (hk : k≤N) (hp : p≤N) (hf : f≤N) :
    prescribedHeaderCost k p f≤40*wordLength N := by
  have hkb := bits_length_le_wordLength_of_le hk
  have hpb := bits_length_le_wordLength_of_le hp
  have hfb := bits_length_le_wordLength_of_le hf
  have hkw := wordLength_mono hk
  have hpw := wordLength_mono hp
  have hfw := wordLength_mono hf
  have hW := wordLength_pos N
  unfold prescribedHeaderCost
  omega

def prescribedProblemParserPrefix : Program :=
  prescribedHeaderInstructions++relocateProgram 3 networkParserPrefix

theorem prescribedProblemParserPrefix_length : prescribedProblemParserPrefix.length=48 := rfl

/-- Parse the actual three-word prescribed header and all source network records; no m is read or guessed. -/
theorem machineSteps_prescribedProblemParser (tail : Program) (oracle : Oracle) (Φ : Network) (k : ℕ) :
    ∃ result,
      machineSteps (prescribedProblemParserPrefix++tail) oracle (7+Φ.layers.parserSteps 1)
        (initialState (prescribedProblemEncoding Φ k))=some result ∧
      result.pc=48 ∧ result.halted=false ∧
      ParserNetworkData (prescribedHeaderResult Φ k) result Φ [] ∧
      result.memory 0=0 ∧ result.memory 1=k ∧ result.memory 2=(Φ.p : ℕ) ∧
      result.memory 3=Φ.f.val ∧
      result.elapsed≤16000*Φ.S (Φ.chosenPrecision k)*wordLength (64*Φ.S (Φ.chosenPrecision k)) := by
  let header := prescribedHeaderResult Φ k
  let start := networkParserInputState {header with input:=Φ.layers.encode}
  obtain ⟨parsed,hparse,hpc,hh,hdata,htime⟩ :=
    machineSteps_networkParser_network [] oracle header Φ (Φ.chosenPrecision k) []
  simp only [List.append_nil] at hparse
  change machineSteps networkParserPrefix oracle (4+Φ.layers.parserSteps 1) start=some parsed at hparse
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate prescribedHeaderInstructions networkParserPrefix
    tail 3 rfl oracle (4+Φ.layers.parserSteps 1) start parsed hparse header.elapsed
  have hentry : start.relocate 3 header.elapsed=header := rfl
  rw [hentry] at hrel
  let result := parsed.relocate 3 elapsed
  have hheader : machineSteps (prescribedProblemParserPrefix++tail) oracle 3
      (initialState (prescribedProblemEncoding Φ k))=some header := by
    simpa only [prescribedProblemParserPrefix,List.append_assoc,header] using
      machineSteps_prescribedHeader (relocateProgram 3 networkParserPrefix++tail) oracle Φ k
  have hd : ParserNetworkData header result Φ [] := hdata.relocate 3 elapsed
  refine ⟨result,?_,?_,hh,hd,
    (hd.header ⟨0,by decide⟩).trans rfl,(hd.header ⟨1,by decide⟩).trans rfl,
    (hd.header ⟨2,by decide⟩).trans rfl,(hd.header ⟨3,by decide⟩).trans rfl,?_⟩
  · rw [show 7+Φ.layers.parserSteps 1=3+(4+Φ.layers.parserSteps 1) by omega,
      machineSteps_add,hheader,Option.bind_some]
    exact hrel
  · change 3+parsed.pc=48
    rw [hpc]
  · let S := Φ.S (Φ.chosenPrecision k)
    let W := wordLength (64*S)
    have hs : 0<S := Φ.S_pos _
    have hw : 0<W := wordLength_pos _
    have hSW := Nat.le_mul_of_pos_right S hw
    have hWS := Nat.le_mul_of_pos_left W hs
    have hkS : k≤S := by
      have h := Φ.m_le_S (Φ.chosenPrecision k)
      have hc : Φ.chosenPrecision k=k+1+Nat.clog 2 Φ.R := rfl
      dsimp [S]
      omega
    have hhead := prescribedHeaderCost_le k Φ.p Φ.f.val S hkS (Φ.p_le_S _)
      ((Nat.le_of_lt_succ Φ.f.isLt).trans (Φ.p_le_S _))
    have hmono := wordLength_mono (show S≤64*S by omega)
    have hhead' : header.elapsed≤40*W := hhead.trans (Nat.mul_le_mul_left 40 hmono)
    have hn := networkParser_steps_le_S Φ (Φ.chosenPrecision k)
    change 4+Φ.layers.parserSteps 1≤53*S at hn
    change elapsed+header.elapsed≤header.elapsed+parsed.elapsed+(4+Φ.layers.parserSteps 1)*(3*wordLength 3) at hcost
    rw [show wordLength 3=2 from rfl] at hcost
    change parsed.elapsed≤header.elapsed+15000*S*W at htime
    change elapsed≤16000*S*W
    nlinarith only [hcost,htime,hhead',hn,hSW,hWS]

theorem prescribedProblemParser_steps_le_S (Φ : Network) (k : ℕ) :
    7+Φ.layers.parserSteps 1≤56*Φ.S (Φ.chosenPrecision k) := by
  have hs := Φ.S_pos (Φ.chosenPrecision k)
  have hn := networkParser_steps_le_S Φ (Φ.chosenPrecision k)
  omega

end Autoformalization.ReLUQuadrature
