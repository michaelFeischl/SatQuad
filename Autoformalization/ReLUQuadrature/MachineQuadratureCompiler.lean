module

public import Autoformalization.ReLUQuadrature.MachineQuadratureCompilerPrograms
public import Autoformalization.ReLUQuadrature.MachineSourceCompiler

/-! Complete source-byte executions for the fixed quadrature compiler programs. -/

public section
namespace Autoformalization.ReLUQuadrature

theorem machineRun_quadratureCNFCompiler (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k≤m) :
    ∃ fuel result, fuel≤50000*Φ.S m ∧
      machineRun quadratureCNFCompilerProgram o fuel (problemEncoding Φ m k)=some result ∧
      result.pc=1765 ∧ result.halted=true ∧ result.outputBits=(Φ.quadratureCNF m k hk).encode ∧
      result.queries=[] ∧
      result.elapsed≤100000000*Φ.S m*wordLength (1024*Φ.S m)+2*(Φ.quadratureCNF m k hk).encode.length := by
  obtain ⟨ns,s,hns,hsource,post,scost⟩ := machineSteps_countingSourceCompiler
    (relocateProgram 1422 quadratureCNFFinalProgram) o Φ m k hk
  let localFrame := {s with pc:=0}
  obtain ⟨nf,t,hnf,hfinal,tpc,th,tout,_,_,_,thist,tcost⟩ :=
    machineSteps_quadratureCNFFinal_of_post o Φ m k hk localFrame post.resetPC
  obtain ⟨elapsed,hrel,relCost⟩ := machineSteps_relocate countingSourceCompilerPrefix quadratureCNFFinalProgram []
    1422 countingSourceCompilerPrefix_length o nf localFrame t hfinal s.elapsed
  have hentry : localFrame.relocate 1422 s.elapsed=s := by
    change {s with pc:=1422}=s
    rw [←post.pc_eq]
  rw [hentry,List.append_nil] at hrel
  let result := t.relocate 1422 elapsed
  have hrun : machineSteps quadratureCNFCompilerProgram o (ns+nf) (initialState (problemEncoding Φ m k))=some result := by
    rw [quadratureCNFCompilerProgram,machineSteps_add,hsource,Option.bind_some]
    exact hrel
  refine ⟨ns+nf,result,by omega,machineRunFrom_of_steps _ _ _ _ _ hrun th,?_,th,tout,?_,?_⟩
  · change 1422+t.pc=1765
    omega
  · change t.queriesRev.reverse=[]
    rw [thist,List.reverse_nil]
  · have sw := Nat.le_mul_of_pos_right (Φ.S m) (wordLength_pos (1024*Φ.S m))
    change elapsed+s.elapsed≤s.elapsed+t.elapsed+nf*(3*wordLength 1422) at relCost
    rw [show wordLength 1422=11 from rfl] at relCost
    change t.elapsed≤s.elapsed+20000000*Φ.S m*wordLength (1024*Φ.S m)+
      2*(Φ.quadratureCNF m k hk).encode.length at tcost
    change elapsed≤_
    nlinarith only [scost,tcost,relCost,hnf,sw]

theorem machineRun_quadratureCompiler (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k≤m)
    (hanswer : ∀ γ : CountingCNF, o.answer γ.encode=encodeNat γ.modelCount) :
    ∃ fuel result, fuel≤50000*Φ.S m ∧
      machineRun quadratureCompilerProgram o fuel (problemEncoding Φ m k)=some result ∧
      result.pc=1856 ∧ result.halted=true ∧ result.outputBits=quadratureEncoding (Φ.quadratureCNF m k hk) m k ∧
      result.queries=[(Φ.quadratureCNF m k hk).encode] ∧
      result.elapsed≤100000000*Φ.S m*wordLength (1024*Φ.S m)+
        2*(Φ.quadratureCNF m k hk).encode.length+o.cost (Φ.quadratureCNF m k hk).encode := by
  obtain ⟨ns,s,hns,hsource,post,scost⟩ := machineSteps_countingSourceCompiler
    (relocateProgram 1422 quadratureFinalProgram) o Φ m k hk
  let localFrame := {s with pc:=0}
  obtain ⟨nf,t,hnf,hfinal,tpc,th,tout,_,_,_,thist,tcost⟩ :=
    machineSteps_quadratureFinal_of_post o Φ m k hk localFrame post.resetPC hanswer
  obtain ⟨elapsed,hrel,relCost⟩ := machineSteps_relocate countingSourceCompilerPrefix quadratureFinalProgram []
    1422 countingSourceCompilerPrefix_length o nf localFrame t hfinal s.elapsed
  have hentry : localFrame.relocate 1422 s.elapsed=s := by
    change {s with pc:=1422}=s
    rw [←post.pc_eq]
  rw [hentry,List.append_nil] at hrel
  let result := t.relocate 1422 elapsed
  have hrun : machineSteps quadratureCompilerProgram o (ns+nf) (initialState (problemEncoding Φ m k))=some result := by
    rw [quadratureCompilerProgram,machineSteps_add,hsource,Option.bind_some]
    exact hrel
  refine ⟨ns+nf,result,by omega,machineRunFrom_of_steps _ _ _ _ _ hrun th,?_,th,tout,thist,?_⟩
  · change 1422+t.pc=1856
    omega
  · have sw := Nat.le_mul_of_pos_right (Φ.S m) (wordLength_pos (1024*Φ.S m))
    change elapsed+s.elapsed≤s.elapsed+t.elapsed+nf*(3*wordLength 1422) at relCost
    rw [show wordLength 1422=11 from rfl] at relCost
    change t.elapsed≤s.elapsed+20000000*Φ.S m*wordLength (1024*Φ.S m)+
      2*(Φ.quadratureCNF m k hk).encode.length+o.cost (Φ.quadratureCNF m k hk).encode at tcost
    change elapsed≤_
    nlinarith only [scost,tcost,relCost,hnf,sw]

theorem machineRun_prescribedQuadratureCompiler (o : Oracle) (Φ : Network) (k : ℕ)
    (hanswer : ∀ γ : CountingCNF, o.answer γ.encode=encodeNat γ.modelCount) :
    let m := Φ.chosenPrecision k
    let β := Φ.quadratureCNF m k (Φ.le_chosenPrecision k)
    ∃ fuel result, fuel≤50000*Φ.S m ∧
      machineRun prescribedQuadratureCompilerProgram o fuel (prescribedProblemEncoding Φ k)=some result ∧
      result.pc=1909 ∧ result.halted=true ∧ result.outputBits=quadratureEncoding β m k ∧
      result.queries=[β.encode] ∧
      result.elapsed≤100000000*Φ.S m*wordLength (1024*Φ.S m)+2*β.encode.length+o.cost β.encode := by
  let m := Φ.chosenPrecision k
  let β := Φ.quadratureCNF m k (Φ.le_chosenPrecision k)
  obtain ⟨ns,s,hns,hsource,post,scost⟩ := machineSteps_prescribedSourceCompiler
    (relocateProgram 1475 quadratureFinalProgram) o Φ k
  let localFrame := {s with pc:=0}
  obtain ⟨nf,t,hnf,hfinal,tpc,th,tout,_,_,_,thist,tcost⟩ :=
    machineSteps_quadratureFinal_of_post o Φ m k (Φ.le_chosenPrecision k) localFrame post.resetPC hanswer
  have prescribedFuel : nf≤14000*Φ.S (Φ.chosenPrecision k) := hnf
  obtain ⟨elapsed,hrel,relCost⟩ := machineSteps_relocate prescribedSourceCompilerPrefix quadratureFinalProgram []
    1475 prescribedSourceCompilerPrefix_length o nf localFrame t hfinal s.elapsed
  have hentry : localFrame.relocate 1475 s.elapsed=s := by
    change {s with pc:=1475}=s
    rw [←post.pc_eq]
  rw [hentry,List.append_nil] at hrel
  let result := t.relocate 1475 elapsed
  have hrun : machineSteps prescribedQuadratureCompilerProgram o (ns+nf)
      (initialState (prescribedProblemEncoding Φ k))=some result := by
    rw [prescribedQuadratureCompilerProgram,machineSteps_add,hsource,Option.bind_some]
    exact hrel
  refine ⟨ns+nf,result,by omega,machineRunFrom_of_steps _ _ _ _ _ hrun th,?_,th,tout,thist,?_⟩
  · change 1475+t.pc=1909
    omega
  · have sw := Nat.le_mul_of_pos_right (Φ.S m) (wordLength_pos (1024*Φ.S m))
    change elapsed+s.elapsed≤s.elapsed+t.elapsed+nf*(3*wordLength 1475) at relCost
    rw [show wordLength 1475=11 from rfl] at relCost
    change t.elapsed≤s.elapsed+20000000*Φ.S m*wordLength (1024*Φ.S m)+2*β.encode.length+o.cost β.encode at tcost
    change s.elapsed≤30000000*Φ.S m*wordLength (1024*Φ.S m) at scost
    change elapsed≤_
    nlinarith only [scost,tcost,relCost,hnf,sw]

end Autoformalization.ReLUQuadrature
