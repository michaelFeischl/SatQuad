module

public import Autoformalization.ReLUQuadrature.PrescribedInitialization
public import Autoformalization.ReLUQuadrature.ProblemParser
import Mathlib.Tactic.Linarith

/-! Actual explicit-precision input initialization for the ordinary circuit and counting programs. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def problemInitializationSetup : Program := problemParserPrefix++[.copy 30 5]
def problemInitializationPrefix : Program :=
  problemInitializationSetup++relocateProgram 50 computeWidthPrefix

def problemInitializationPrepared (s : MachineState) : MachineState :=
  { s.write 30 (s.memory 5) with
    pc:=50
    elapsed:=s.elapsed+22+wordLength (s.memory 5) }

theorem problemInitializationSetup_length : problemInitializationSetup.length=50 := rfl

theorem problemInitializationPrefix_length : problemInitializationPrefix.length=79 := rfl

theorem machineSteps_problemInitialization_prepare (tail : Program) (oracle : Oracle)
    (s : MachineState) (hp : s.pc=49) (hh : s.halted=false) :
    machineSteps (problemInitializationSetup++tail) oracle 1 s=
      some (problemInitializationPrepared s) := by
  simp [problemInitializationSetup,problemInitializationPrepared,problemParserPrefix,
    headerInstructions,networkParserPrefix,relocateProgram,Instruction.relocate,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,
    Instruction.immediates,wordLength]
  omega

/-- Explicit m,k are parsed from the source bytes and the safe signed width is actually computed. -/
theorem machineSteps_problemInitialization (tail : Program) (oracle : Oracle)
    (Φ : Network) (m k : ℕ) (hk : k≤m) :
    ∃ steps result,
      steps≤110*Φ.S m ∧
      machineSteps (problemInitializationPrefix++tail) oracle steps
        (initialState (problemEncoding Φ m k))=some result ∧
      result.pc=79 ∧ result.halted=false ∧
      result.memory 0=m ∧ result.memory 1=k ∧ result.memory 2=(Φ.p : ℕ) ∧
      result.memory 3=Φ.f.val ∧ result.memory 13=Φ.depth ∧
      result.memory 14=Φ.maxWidth ∧ result.memory 20=Φ.B m ∧
      result.memory 30=32+Φ.layers.parameterWords.length ∧
      (∀ i : Fin Φ.layers.parameterWords.length,
        result.memory (32+i.val)=Φ.layers.parameterWords[i.val]) ∧
      result.input=[] ∧ result.answer=[] ∧ result.outputRev=[] ∧
      result.queryRev=[] ∧ result.queriesRev=[] ∧
      result.elapsed≤24000*Φ.S m*wordLength (64*Φ.S m) := by
  obtain ⟨a,ha,hap,hah,hdata,ham,hak,haparam,haf,hacost⟩ :=
    machineSteps_problemParser ([.copy 30 5]++relocateProgram 50 computeWidthPrefix++tail) oracle Φ m k hk
  let prepared := problemInitializationPrepared a
  let localFrame : MachineState := {prepared with pc:=0,elapsed:=0}
  have h0 : localFrame.memory 0=m := ham
  have h1 : localFrame.memory 1=k := hak
  have h2 : localFrame.memory 2=(Φ.p : ℕ) := haparam
  have h3 : localFrame.memory 3=Φ.f.val := haf
  have h13 : localFrame.memory 13=Φ.depth := hdata.depth
  have h14 : localFrame.memory 14=Φ.maxWidth := hdata.maxWidth
  obtain ⟨c,hc,hcp,hch,hB,hmem,hci,hca,hco,hcq,hchist,hccost⟩ :=
    machineSteps_computeWidth_network [] oracle Φ m k hk localFrame h0 h1 h2 h3 h13 h14
  have hlocal : computeWidthEntry localFrame=localFrame := by
    simp only [computeWidthEntry,localFrame,prepared,problemInitializationPrepared,MachineState.write,hah]
  rw [hlocal,List.append_nil] at hc
  let nc := computeWidthFuel localFrame
  have hnc : nc≤50*Φ.S m := computeWidthFuel_network_le localFrame Φ m h2 h14
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate problemInitializationSetup
    computeWidthPrefix tail 50 problemInitializationSetup_length oracle nc localFrame c hc prepared.elapsed
  have hentry : localFrame.relocate 50 prepared.elapsed=prepared := rfl
  rw [hentry] at hrel
  let result := c.relocate 50 elapsed
  have hframe (i : ℕ) (hi : i < 4 ∨ (6 < i ∧ (i < 16 ∨ 20 < i))) :
      result.memory i=localFrame.memory i := hmem i hi
  have hheap (i : Fin Φ.layers.parameterWords.length) :
      localFrame.memory (32+i.val)=Φ.layers.parameterWords[i.val] := by
    simpa only [localFrame,prepared,problemInitializationPrepared,MachineState.write,
      show 32+i.val≠30 by omega,↓reduceIte] using hdata.get i
  have hparseSteps : 8+Φ.layers.parserSteps 1≤57*Φ.S m := by
    have hn := networkParser_steps_le_S Φ m
    have hs := Φ.S_pos m
    omega
  refine ⟨8+Φ.layers.parserSteps 1+1+nc,result,?_,?_,?_,hch,
    (hframe 0 (by decide)).trans h0,(hframe 1 (by decide)).trans h1,
    (hframe 2 (by decide)).trans h2,(hframe 3 (by decide)).trans h3,
    (hframe 13 (by decide)).trans h13,(hframe 14 (by decide)).trans h14,hB,
    (hframe 30 (by decide)).trans hdata.pointer,?_,hci.trans hdata.input,
    hca.trans hdata.answer,hco.trans hdata.output,hcq.trans hdata.query,
    hchist.trans hdata.history,?_⟩
  · have hs := Φ.S_pos m
    omega
  · have ha' : machineSteps (problemInitializationPrefix++tail) oracle (8+Φ.layers.parserSteps 1)
        (initialState (problemEncoding Φ m k))=some a := by
      simpa only [problemInitializationPrefix,problemInitializationSetup,List.append_assoc] using ha
    have hprepare : machineSteps (problemInitializationPrefix++tail) oracle 1 a=some prepared := by
      simpa only [problemInitializationPrefix,List.append_assoc] using
        machineSteps_problemInitialization_prepare (relocateProgram 50 computeWidthPrefix++tail) oracle a hap hah
    rw [machineSteps_add,machineSteps_add,ha',Option.bind_some,hprepare,Option.bind_some]
    exact hrel
  · change 50+c.pc=79
    rw [hcp]
  · intro i
    exact (hframe _ (by omega)).trans (hheap i)
  · let S := Φ.S m
    let W := wordLength (64*S)
    have hs : 0<S := Φ.S_pos m
    have hw : 0<W := wordLength_pos _
    have hSW : S≤S*W := Nat.le_mul_of_pos_right S hw
    have hWS : W≤S*W := Nat.le_mul_of_pos_left W hs
    have hSWpos := Nat.mul_pos hs hw
    have hmono : wordLength S≤W := wordLength_mono (by omega)
    have hscaled := Nat.mul_le_mul_left (6000*S) hmono
    have hlen := Φ.parameterWords_length_le_S m
    have hptr : a.memory 5≤64*S := by rw [hdata.pointer]; change Φ.layers.parameterWords.length≤7*S at hlen; omega
    have hptrW := wordLength_mono hptr
    change nc≤50*S at hnc
    change a.elapsed≤16000*S*W at hacost
    change c.elapsed≤0+6000*S*wordLength S at hccost
    change elapsed+0≤a.elapsed+22+wordLength (a.memory 5)+c.elapsed+nc*(3*wordLength 50) at hcost
    rw [show wordLength 50=6 from rfl] at hcost
    change elapsed≤24000*S*W
    nlinarith only [hacost,hccost,hcost,hnc,hSW,hscaled,hWS,hSWpos,hptrW]

end Autoformalization.ReLUQuadrature
