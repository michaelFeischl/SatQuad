module

public import Autoformalization.ReLUQuadrature.CompilerMetadata
public import Autoformalization.ReLUQuadrature.ProblemInitialization

/-! The actual ordinary input parser, width computation and complete workspace allocation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def compilerWorkspacePrefix : Program :=
  problemInitializationPrefix++relocateProgram 79 workspaceAllocationPrefix

theorem compilerWorkspacePrefix_length : compilerWorkspacePrefix.length=153 := by
  simp [compilerWorkspacePrefix,problemInitializationPrefix_length,workspaceAllocationPrefix_length]

/-- Every header, parameter and address cell is produced from the actual source encoding. -/
theorem machineSteps_compilerWorkspace (tail : Program) (o : Oracle) (Φ : Network)
    (m k : ℕ) (hk : k ≤ m) :
    ∃ steps result, steps ≤ 230*Φ.S m ∧
      machineSteps (compilerWorkspacePrefix++tail) o steps (initialState (problemEncoding Φ m k))=some result ∧
      CompilerWorkspacePost Φ m k 153 result ∧
      result.elapsed ≤ 100000*Φ.S m*wordLength (1024*Φ.S m) := by
  obtain ⟨ns,s,hns,hs,hpc,hh,h0,h1,h2,h3,h13,h14,h20,h30,hparams,hi,ha,ho,hq,hist,hcost⟩ :=
    machineSteps_problemInitialization (relocateProgram 79 workspaceAllocationPrefix++tail) o Φ m k hk
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨nr,r,hnr,hr,rpc,rh,r5,r8,r12,r21,r23,r30,r31,rmeta,rframe,rheads,rports,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_workspaceAllocation [] o localFrame Φ m k hk rfl hh h0 h1 h2 h3 h13 h14 h20 h30
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hrel,relcost⟩ := machineSteps_relocate problemInitializationPrefix workspaceAllocationPrefix
    tail 79 problemInitializationPrefix_length o nr localFrame r hr s.elapsed
  have hentry : localFrame.relocate 79 s.elapsed=s := by
    change {s with pc:=79}=s
    rw [← hpc]
  rw [hentry] at hrel
  let result := r.relocate 79 elapsed
  have headers (i : Fin 4) : result.memory i.val=s.memory i.val := rheads i
  have ports (a : ℕ) (ha : a∈[13,14,20]) : result.memory a=s.memory a := rports a ha
  have metadata : workspaceHeaderWords localFrame++compilerAddressWords (Φ.compilerWorkspace m)=
      Φ.compilerMetadataWords m k := by
    simp only [workspaceHeaderWords,localFrame,h0,h1,h2,h3,h13,h14,h20,Network.compilerMetadataWords]
  refine ⟨ns+nr,result,by omega,?_,?_,?_⟩
  · simp only [compilerWorkspacePrefix,List.append_assoc] at hs ⊢
    rw [machineSteps_add,hs,Option.bind_some]
    exact hrel
  · refine ⟨?_,rh,(headers ⟨0,by decide⟩).trans h0,(headers ⟨1,by decide⟩).trans h1,
      (headers ⟨2,by decide⟩).trans h2,(headers ⟨3,by decide⟩).trans h3,
      (ports 13 (by simp)).trans h13,(ports 14 (by simp)).trans h14,(ports 20 (by simp)).trans h20,
      r5,r8,r12,r21,r23,r30,r31,?_,?_,ri.trans hi,ra.trans ha,ro.trans ho,rq.trans hq,rhist.trans hist⟩
    · change 79+r.pc=153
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
  · have W := wordLength_pos (1024*Φ.S m)
    have hmono := wordLength_mono (show 64*Φ.S m ≤ 1024*Φ.S m by omega)
    have initCost := hcost.trans (Nat.mul_le_mul_left (24000*Φ.S m) hmono)
    have stepW := Nat.le_mul_of_pos_right nr W
    have stepBound := Nat.mul_le_mul_right (wordLength (1024*Φ.S m)) hnr
    change r.elapsed ≤ 0+60000*Φ.S m*wordLength (1024*Φ.S m) at rcost
    change elapsed+0 ≤ s.elapsed+r.elapsed+nr*(3*wordLength 79) at relcost
    rw [show wordLength 79=7 from rfl] at relcost
    change elapsed ≤ _
    nlinarith only [initCost,rcost,relcost,stepW,stepBound]

end Autoformalization.ReLUQuadrature
