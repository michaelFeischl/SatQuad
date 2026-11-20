module

public import Autoformalization.ReLUQuadrature.PrescribedPrecision
public import Autoformalization.ReLUQuadrature.MachineComputeWidthNetwork
import Mathlib.Tactic.Linarith

/-! Full actual prescribed-input initialization, including the derived precision and safe word width. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem computeWidthFuel_network_le (frame : MachineState) (Φ : Network) (m : ℕ)
    (hp : frame.memory 2=(Φ.p : ℕ)) (hw : frame.memory 14=Φ.maxWidth) :
    computeWidthFuel frame≤50*Φ.S m := by
  have hsum : frame.memory 2+computeWidthLog frame≤Φ.S m := by
    simpa only [hp,computeWidthLog,hw] using Φ.p_clog_le_S m
  have hlog : computeWidthLog frame≤wordLength (Φ.S m) := by
    rw [computeWidthLog,hw,clog_succ_eq_bits_length]
    exact bits_length_le_wordLength_of_le (Φ.maxWidth_le_S m)
  have hbits := bits_length_le_wordLength_of_le hsum
  have hfuel := multiplyFuel_le (frame.memory 2+computeWidthLog frame)
  have hs := Φ.S_pos m
  have hword : wordLength (Φ.S m)≤2*Φ.S m := by
    have hl := Nat.log2_le_self (Φ.S m)
    unfold wordLength
    omega
  unfold computeWidthFuel
  omega

def prescribedInitializationPrefix : Program :=
  prescribedPrecisionPrefix++relocateProgram 103 computeWidthPrefix

theorem prescribedInitializationPrefix_length : prescribedInitializationPrefix.length=132 := by
  simp only [prescribedInitializationPrefix,List.length_append,prescribedPrecisionPrefix_length,
    relocateProgram,List.length_map]
  rfl

/-- Both m and B are computed from the actual prescribed input by one fixed instruction prefix. -/
theorem machineSteps_prescribedInitialization (tail : Program) (oracle : Oracle)
    (Φ : Network) (k : ℕ) :
    ∃ steps result,
      steps≤270*Φ.S (Φ.chosenPrecision k) ∧
      machineSteps (prescribedInitializationPrefix++tail) oracle steps
        (initialState (prescribedProblemEncoding Φ k))=some result ∧
      result.pc=132 ∧ result.halted=false ∧
      result.memory 0=Φ.chosenPrecision k ∧ result.memory 1=k ∧ result.memory 2=(Φ.p : ℕ) ∧
      result.memory 3=Φ.f.val ∧ result.memory 13=Φ.depth ∧
      result.memory 14=Φ.maxWidth ∧ result.memory 20=Φ.B (Φ.chosenPrecision k) ∧
      result.memory 21=Φ.R ∧ result.memory 30=32+Φ.layers.parameterWords.length ∧
      (∀ i : Fin Φ.layers.parameterWords.length,
        result.memory (32+i.val)=Φ.layers.parameterWords[i.val]) ∧
      result.input=[] ∧ result.answer=[] ∧ result.outputRev=[] ∧
      result.queryRev=[] ∧ result.queriesRev=[] ∧
      result.elapsed≤240000*Φ.S (Φ.chosenPrecision k)*wordLength (64*Φ.S (Φ.chosenPrecision k)) := by
  obtain ⟨na,a,hna,ha,hap,hah,ham,hak,haparam,haf,haL,haw,haR,haend,haram,
    hai,haa,hao,haq,hahist,hacost⟩ :=
    machineSteps_prescribedPrecision (relocateProgram 103 computeWidthPrefix++tail) oracle Φ k
  let localFrame : MachineState := {a with pc:=0,elapsed:=0}
  have hkchosen : k≤Φ.chosenPrecision k := by
    change k≤k+1+Nat.clog 2 Φ.R
    omega
  obtain ⟨c,hc,hcp,hch,hB,hmem,hci,hca,hco,hcq,hchist,hccost⟩ :=
    machineSteps_computeWidth_network [] oracle Φ (Φ.chosenPrecision k) k hkchosen
      localFrame ham hak haparam haf haL haw
  have hlocal : computeWidthEntry localFrame=localFrame := by
    simp only [computeWidthEntry,localFrame,hah]
  rw [hlocal,List.append_nil] at hc
  let nc := computeWidthFuel localFrame
  have hnc : nc≤50*Φ.S (Φ.chosenPrecision k) :=
    computeWidthFuel_network_le localFrame Φ (Φ.chosenPrecision k) haparam haw
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate prescribedPrecisionPrefix
    computeWidthPrefix tail 103 prescribedPrecisionPrefix_length oracle nc localFrame c hc a.elapsed
  have hentry : localFrame.relocate 103 a.elapsed=a := by
    change {a with pc:=103}=a
    rw [←hap]
  rw [hentry] at hrel
  let result := c.relocate 103 elapsed
  have hm (i : ℕ) (hi : i < 4 ∨ (6 < i ∧ (i < 16 ∨ 20 < i))) :
      result.memory i=a.memory i := hmem i hi
  refine ⟨na+nc,result,by omega,?_,?_,hch,
    (hm 0 (by decide)).trans ham,(hm 1 (by decide)).trans hak,
    (hm 2 (by decide)).trans haparam,(hm 3 (by decide)).trans haf,
    (hm 13 (by decide)).trans haL,(hm 14 (by decide)).trans haw,hB,
    (hm 21 (by decide)).trans haR,(hm 30 (by decide)).trans haend,?_,
    hci.trans hai,hca.trans haa,hco.trans hao,hcq.trans haq,hchist.trans hahist,?_⟩
  · rw [machineSteps_add]
    have ha' : machineSteps (prescribedInitializationPrefix++tail) oracle na
        (initialState (prescribedProblemEncoding Φ k))=some a := by
      simpa only [prescribedInitializationPrefix,List.append_assoc] using ha
    rw [ha',Option.bind_some]
    exact hrel
  · change 103+c.pc=132
    rw [hcp]
  · intro i
    exact (hm _ (by omega)).trans (haram i)
  · let S := Φ.S (Φ.chosenPrecision k)
    let W := wordLength (64*S)
    have hw : 0<W := wordLength_pos _
    have hSW : S≤S*W := Nat.le_mul_of_pos_right S hw
    have hmono : wordLength S≤W := wordLength_mono (by omega)
    have hscaled := Nat.mul_le_mul_left (6000*S) hmono
    change nc≤50*S at hnc
    change a.elapsed≤230000*S*W at hacost
    change c.elapsed≤0+6000*S*wordLength S at hccost
    change elapsed+0≤a.elapsed+c.elapsed+nc*(3*wordLength 103) at hcost
    rw [show wordLength 103=7 from rfl] at hcost
    change elapsed≤240000*S*W
    nlinarith only [hacost,hccost,hcost,hnc,hSW,hscaled]

end Autoformalization.ReLUQuadrature
