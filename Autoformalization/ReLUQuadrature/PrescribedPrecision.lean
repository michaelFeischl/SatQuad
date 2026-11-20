module

public import Autoformalization.ReLUQuadrature.PrescribedArchitecture
public import Autoformalization.ReLUQuadrature.MachineChosenPrecision
import Mathlib.Tactic.Linarith

/-! Actual source-prescribed precision from input bytes, through parsing and architecture multiplication. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def prescribedPrecisionPrefix : Program :=
  prescribedArchitecturePrefix++relocateProgram 94 chosenPrecisionPrefix

theorem prescribedPrecisionPrefix_length : prescribedPrecisionPrefix.length=103 := by
  simp only [prescribedPrecisionPrefix,List.length_append,prescribedArchitecturePrefix_length,
    relocateProgram,List.length_map,chosenPrecisionPrefix_length]

/-- The complete fixed prefix obtains m from the source input, without an extra precision word. -/
theorem machineSteps_prescribedPrecision (tail : Program) (oracle : Oracle)
    (Φ : Network) (k : ℕ) :
    ∃ steps result,
      steps≤220*Φ.S (Φ.chosenPrecision k) ∧
      machineSteps (prescribedPrecisionPrefix++tail) oracle steps
        (initialState (prescribedProblemEncoding Φ k))=some result ∧
      result.pc=103 ∧ result.halted=false ∧
      result.memory 0=Φ.chosenPrecision k ∧ result.memory 1=k ∧ result.memory 2=(Φ.p : ℕ) ∧
      result.memory 3=Φ.f.val ∧ result.memory 13=Φ.depth ∧
      result.memory 14=Φ.maxWidth ∧ result.memory 21=Φ.R ∧
      result.memory 30=32+Φ.layers.parameterWords.length ∧
      (∀ i : Fin Φ.layers.parameterWords.length,
        result.memory (32+i.val)=Φ.layers.parameterWords[i.val]) ∧
      result.input=[] ∧ result.answer=[] ∧ result.outputRev=[] ∧
      result.queryRev=[] ∧ result.queriesRev=[] ∧
      result.elapsed≤230000*Φ.S (Φ.chosenPrecision k)*wordLength (64*Φ.S (Φ.chosenPrecision k)) := by
  obtain ⟨na,a,hna,ha,hap,hah,_,hak,haparam,haf,haL,haw,haR,haend,haram,
    hai,haa,hao,haq,hahist,hacost⟩ :=
    machineSteps_prescribedArchitecture (relocateProgram 94 chosenPrecisionPrefix++tail) oracle Φ k
  let localFrame : MachineState := {a with pc:=0,elapsed:=0}
  obtain ⟨nc,c,hnc,hc,hcp,hch,hcm,hmem,hci,hca,hco,hcq,hchist,hccost⟩ :=
    machineSteps_chosenPrecision_network [] oracle localFrame Φ k rfl hah hak haR
  simp only [List.append_nil] at hc
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate prescribedArchitecturePrefix
    chosenPrecisionPrefix tail 94 prescribedArchitecturePrefix_length oracle nc localFrame c hc a.elapsed
  have hentry : localFrame.relocate 94 a.elapsed=a := by
    change {a with pc:=94}=a
    rw [←hap]
  rw [hentry] at hrel
  let result := c.relocate 94 elapsed
  have hm (i : ℕ) (h0 : i≠0) (h4 : i≠4) (h5 : i≠5) (h6 : i≠6) :
      result.memory i=a.memory i := hmem i h0 h4 h5 h6
  refine ⟨na+nc,result,?_,?_,?_,hch,hcm,
    (hm 1 (by decide) (by decide) (by decide) (by decide)).trans hak,
    (hm 2 (by decide) (by decide) (by decide) (by decide)).trans haparam,
    (hm 3 (by decide) (by decide) (by decide) (by decide)).trans haf,
    (hm 13 (by decide) (by decide) (by decide) (by decide)).trans haL,
    (hm 14 (by decide) (by decide) (by decide) (by decide)).trans haw,
    (hm 21 (by decide) (by decide) (by decide) (by decide)).trans haR,
    (hm 30 (by decide) (by decide) (by decide) (by decide)).trans haend,?_,
    hci.trans hai,hca.trans haa,hco.trans hao,hcq.trans haq,hchist.trans hahist,?_⟩
  · omega
  · rw [machineSteps_add]
    have ha' : machineSteps (prescribedPrecisionPrefix++tail) oracle na
        (initialState (prescribedProblemEncoding Φ k))=some a := by
      simpa only [prescribedPrecisionPrefix,List.append_assoc] using ha
    rw [ha',Option.bind_some]
    exact hrel
  · change 94+c.pc=103
    rw [hcp]
  · intro i
    exact (hm _ (by omega) (by omega) (by omega) (by omega)).trans (haram i)
  · let S := Φ.S (Φ.chosenPrecision k)
    let W := wordLength (64*S)
    have hw : 0<W := wordLength_pos _
    have hSW : S≤S*W := Nat.le_mul_of_pos_right S hw
    change nc≤8*S at hnc
    change a.elapsed≤225000*S*W at hacost
    change c.elapsed≤0+900*S at hccost
    change elapsed+0≤a.elapsed+c.elapsed+nc*(3*wordLength 94) at hcost
    rw [show wordLength 94=7 from rfl] at hcost
    change elapsed≤230000*S*W
    nlinarith only [hacost,hccost,hcost,hnc,hSW]

end Autoformalization.ReLUQuadrature
