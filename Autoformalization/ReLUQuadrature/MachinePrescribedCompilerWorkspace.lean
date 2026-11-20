module

public import Autoformalization.ReLUQuadrature.CompilerMetadata
public import Autoformalization.ReLUQuadrature.PrescribedInitialization

/-! The actual prescribed-precision input parser, width computation and complete workspace allocation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def prescribedCompilerWorkspacePrefix : Program :=
  prescribedInitializationPrefix++relocateProgram 132 workspaceAllocationPrefix

theorem prescribedCompilerWorkspacePrefix_length : prescribedCompilerWorkspacePrefix.length=206 := by
  simp [prescribedCompilerWorkspacePrefix,prescribedInitializationPrefix_length,workspaceAllocationPrefix_length]

/-- Every header, parameter and address cell is produced from the actual source encoding. -/
theorem machineSteps_prescribedCompilerWorkspace (tail : Program) (o : Oracle) (Φ : Network)
    (k : ℕ) :
    ∃ steps result, steps ≤ 390*Φ.S (Φ.chosenPrecision k) ∧
      machineSteps (prescribedCompilerWorkspacePrefix++tail) o steps (initialState (prescribedProblemEncoding Φ k))=some result ∧
      CompilerWorkspacePost Φ (Φ.chosenPrecision k) k 206 result ∧
      result.elapsed ≤ 400000*Φ.S (Φ.chosenPrecision k)*wordLength (1024*Φ.S (Φ.chosenPrecision k)) := by
  have hk : k ≤ Φ.chosenPrecision k := by
    change k ≤ k+1+Nat.clog 2 Φ.R
    omega
  obtain ⟨ns,s,hns,hs,hpc,hh,h0,h1,h2,h3,h13,h14,h20,_hR,h30,hparams,hi,ha,ho,hq,hist,hcost⟩ :=
    machineSteps_prescribedInitialization (relocateProgram 132 workspaceAllocationPrefix++tail) o Φ k
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨nr,r,hnr,hr,rpc,rh,r5,r8,r12,r21,r23,r30,r31,rmeta,rframe,rheads,rports,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_workspaceAllocation [] o localFrame Φ (Φ.chosenPrecision k) k hk rfl hh h0 h1 h2 h3 h13 h14 h20 h30
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hrel,relcost⟩ := machineSteps_relocate prescribedInitializationPrefix workspaceAllocationPrefix
    tail 132 prescribedInitializationPrefix_length o nr localFrame r hr s.elapsed
  have hentry : localFrame.relocate 132 s.elapsed=s := by
    change {s with pc:=132}=s
    rw [← hpc]
  rw [hentry] at hrel
  let result := r.relocate 132 elapsed
  have headers (i : Fin 4) : result.memory i.val=s.memory i.val := rheads i
  have ports (a : ℕ) (ha : a∈[13,14,20]) : result.memory a=s.memory a := rports a ha
  have metadata : workspaceHeaderWords localFrame++compilerAddressWords (Φ.compilerWorkspace (Φ.chosenPrecision k))=
      Φ.compilerMetadataWords (Φ.chosenPrecision k) k := by
    simp only [workspaceHeaderWords,localFrame,h0,h1,h2,h3,h13,h14,h20,Network.compilerMetadataWords]
  refine ⟨ns+nr,result,by omega,?_,?_,?_⟩
  · simp only [prescribedCompilerWorkspacePrefix,List.append_assoc] at hs ⊢
    rw [machineSteps_add,hs,Option.bind_some]
    exact hrel
  · refine ⟨?_,rh,(headers ⟨0,by decide⟩).trans h0,(headers ⟨1,by decide⟩).trans h1,
      (headers ⟨2,by decide⟩).trans h2,(headers ⟨3,by decide⟩).trans h3,
      (ports 13 (by simp)).trans h13,(ports 14 (by simp)).trans h14,(ports 20 (by simp)).trans h20,
      r5,r8,r12,r21,r23,r30,r31,?_,?_,ri.trans hi,ra.trans ha,ro.trans ho,rq.trans hq,rhist.trans hist⟩
    · change 132+r.pc=206
      omega
    · intro i
      have hm := rmeta i
      have he := congrArg (fun l : List ℕ => l[i.val]?) metadata
      rw [List.getElem?_eq_getElem (by exact i.isLt),
        List.getElem?_eq_getElem (by rw [Φ.compilerMetadataWords_length]; exact i.isLt)] at he
      exact hm.trans (Option.some.inj he)
    · intro i
      change r.memory (32+i.val)=_
      rw [rframe _ (by simp only [workspaceAllocationScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]; omega)
        (Or.inl (by change 32+i.val<32+Φ.layers.parameterWords.length; omega))]
      exact hparams i
  · have W := wordLength_pos (1024*Φ.S (Φ.chosenPrecision k))
    have hmono := wordLength_mono (show 64*Φ.S (Φ.chosenPrecision k) ≤ 1024*Φ.S (Φ.chosenPrecision k) by omega)
    have initCost := hcost.trans (Nat.mul_le_mul_left (240000*Φ.S (Φ.chosenPrecision k)) hmono)
    have stepW := Nat.le_mul_of_pos_right nr W
    have stepBound := Nat.mul_le_mul_right (wordLength (1024*Φ.S (Φ.chosenPrecision k))) hnr
    change r.elapsed ≤ 0+60000*Φ.S (Φ.chosenPrecision k)*wordLength (1024*Φ.S (Φ.chosenPrecision k)) at rcost
    change elapsed+0 ≤ s.elapsed+r.elapsed+nr*(3*wordLength 132) at relcost
    rw [show wordLength 132=8 from rfl] at relcost
    change elapsed ≤ _
    nlinarith only [initCost,rcost,relcost,stepW,stepBound]

end Autoformalization.ReLUQuadrature
