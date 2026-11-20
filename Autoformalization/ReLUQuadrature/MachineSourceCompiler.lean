module

public import Autoformalization.ReLUQuadrature.MachineSourceCompilerBounds
public import Autoformalization.ReLUQuadrature.MachineSourceCompilerSteps
public import Autoformalization.ReLUQuadrature.MachineNetworkLayers

/-! Actual source-byte initialization followed by the complete fixed network-layer traversal. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Internal composition consumes the actual grid producer's observations; no traversal result is assumed. -/
theorem machineSteps_sourceCompiler_layers (tail : Program) (o : Oracle) (Φ : Network) (m k N : ℕ)
    (s : MachineState) (hk : k ≤ m) (hmN : m ≤ N) (hN : N ≤ m+k)
    (post : CompilerGridPost Φ m k N 0 s) :
    ∃ steps result, steps ≤ 20000*Φ.S m ∧
      machineSteps (networkLayersPrefix++tail) o steps s=some result ∧
      SourceCompilerPost Φ m k N 1234 result ∧
      result.elapsed ≤ s.elapsed+20000000*Φ.S m*wordLength (1024*Φ.S m) := by
  let ws:=Φ.compilerWorkspace m
  let E:=ws.metadata
  let cap:=1024*Φ.S m
  let wiring : Fin (((1 : ℕ+) : ℕ)*Φ.B m) → Fin (N+1) := fun i =>
    ⟨if i.val<Φ.B m-m then N else i.val-(Φ.B m-m),Φ.sourceGrid_reference_lt m N hmN i⟩
  have wsEq : compilerWorkspace E Φ.maxWidth (Φ.B m) Φ.p=ws := rfl
  have hE : 32 ≤ E := by dsimp [E,ws,Network.compilerWorkspace,compilerWorkspace]; omega
  have hEL : E+64=ws.inputWords := rfl
  have hLC : ws.inputWords ≤ ws.gates := by dsimp [ws,Network.compilerWorkspace,compilerWorkspace]; omega
  obtain ⟨hpB,hbudget,hGC,hNC⟩:=Φ.sourceTraversal_caps m k N hk hN
  obtain ⟨steps,r,hsteps,hr,rp,rcost⟩:=machineSteps_networkLayers tail o Φ.layers wiring s
    E 32 Φ.f.val m Φ.maxWidth (ws.gates+3) cap post.pc_eq post.halted_eq post.metadata_base_eq
    post.parameter_eq post.scale_eq post.width_eq post.wire_eq post.gate_pointer_eq post.exponent_eq
    (by intro i; exact post.addresses_eq i) post.parameters_eq hE (by decide) (by rfl)
    le_rfl (by rw [wsEq]; omega) hbudget hpB hGC hNC
    (by intro i; exact post.grid_eq ⟨i.val,by simpa using i.isLt⟩)
  have hc : (Φ.numeratorCircuit m).gateCount=1+(Φ.layers.circuit Φ.f.val m (Φ.B m)).gateCount := by
    rw [Network.numeratorCircuit,BooleanCircuit.compose_gateCount,Network.gridInputPackedCircuit_gateCount]
  have rm (i : ℕ) (hi : 32 ≤ i) (hmeta : i<E+32 ∨ E+54 ≤ i)
      (hw : i<ws.inputWords ∨ ws.gates ≤ i) (hg : i<ws.gates+3) : r.memory i=s.memory i := by
    exact rp.memory_eq i (Or.inr hi) hmeta (by simpa only [wsEq] using hw) (Or.inl hg)
  have wordsEq:=Φ.numeratorCircuit_spliceWords m N hmN
  have gridWords (i : ℕ) (hi : i<3) : r.memory (ws.gates+i)=0 := by
    rw [rm _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (by omega)]
    exact post.records_eq ⟨i,hi⟩
  refine ⟨steps,r,?_,hr,?_,?_⟩
  · have hs:=Φ.sourceTraversal_scale m
    nlinarith only [hsteps,hs]
  · refine ⟨rp.pc_eq,rp.halted_eq,rp.metadata_eq,rp.next_eq,rp.scale_eq,rp.width_eq,?_,?_,?_,?_,?_,?_,
      rp.input_eq.trans post.input_eq,rp.answer_eq.trans post.answer_eq,rp.output_eq.trans post.output_eq,
      rp.query_eq.trans post.query_eq,rp.history_eq.trans post.history_eq⟩
    · rw [rp.wire_eq,hc]; omega
    · rw [rp.gate_pointer_eq,hc]; change ws.gates+3+3*_=ws.gates+3*(1+_); omega
    · rintro ⟨i,hiLen⟩
      change r.memory (ws.gates+i)=((Φ.numeratorCircuit m).chain.spliceWords N (fun j => j.val))[i]'hiLen
      apply Option.some.inj
      rw [←List.getElem?_eq_getElem hiLen,wordsEq]
      by_cases hi : i<3
      · rw [gridWords i hi,List.getElem?_append_left (by simpa using hi)]
        have hz : i=0 ∨ i=1 ∨ i=2 := by omega
        rcases hz with h|h|h <;> simp [h]
      · have hlen : i-3<((Φ.layers.circuit Φ.f.val m (Φ.B m)).chain.spliceWords (N+1)
            (fun j => if j.val<Φ.B m-m then N else j.val-(Φ.B m-m))).length := by
          rw [wordsEq,List.length_append] at hiLen
          simp only [List.length_cons,List.length_nil] at hiLen
          omega
        have h:=rp.records_eq ⟨i-3,hlen⟩
        rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
        simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
        rw [List.getElem?_eq_getElem hlen]
        change r.memory (ws.gates+3+(i-3))=_ at h
        rw [show ws.gates+i=ws.gates+3+(i-3) by omega]
        exact congrArg some h
    · intro i
      rw [Φ.numeratorCircuit_output_index m N hmN i]
      exact rp.outputs_eq i
    · intro i
      have hi:=i.isLt
      rw [rm (E+i.val) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (by omega)]
      exact post.metadata_eq i
    · intro i
      have hi : 32+i.val<E := by
        change 32+i.val<32+Φ.layers.parameterWords.length
        omega
      rw [rm _ (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (by omega)]
      exact post.parameters_eq i
  · have hs:=Φ.sourceTraversal_scale m
    change r.elapsed ≤ s.elapsed+20000000*Φ.layers.depth*(Φ.maxWidth^2*(Φ.B m*Φ.p.val))*wordLength cap at rcost
    have he:=congrArg (fun x => 20000000*x*wordLength cap) hs
    dsimp only [cap] at rcost he
    nlinarith only [rcost,he]

/-- Internal actual continuation at the producer's real PC, with its original elapsed time charged. -/
theorem machineSteps_sourceCompiler_finish (pre tail : Program) (o : Oracle) (Φ : Network) (m k N : ℕ)
    (s : MachineState) (hk : k ≤ m) (hmN : m ≤ N) (hN : N ≤ m+k)
    (post : CompilerGridPost Φ m k N pre.length s) (hpre : pre.length ≤ 255) :
    ∃ steps result, steps ≤ 20000*Φ.S m ∧
      machineSteps (pre++relocateProgram pre.length networkLayersPrefix++tail) o steps s=some result ∧
      SourceCompilerPost Φ m k N (pre.length+1234) result ∧
      result.elapsed ≤ s.elapsed+21000000*Φ.S m*wordLength (1024*Φ.S m) := by
  let localFrame:={s with pc:=0,elapsed:=0}
  have lp : CompilerGridPost Φ m k N 0 localFrame :=
    ⟨rfl,post.halted_eq,post.metadata_base_eq,post.k_eq,post.p_eq,post.f_eq,post.parameter_eq,
      post.scale_eq,post.width_eq,post.wire_eq,post.gate_pointer_eq,post.records_eq,post.grid_eq,
      post.metadata_eq,post.parameters_eq,post.input_eq,post.answer_eq,post.output_eq,post.query_eq,post.history_eq⟩
  obtain ⟨steps,r,hsteps,hr,rp,rcost⟩:=machineSteps_sourceCompiler_layers [] o Φ m k N localFrame hk hmN hN lp
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hrel,hcost⟩:=machineSteps_relocate pre networkLayersPrefix tail pre.length rfl o steps
    localFrame r hr s.elapsed
  have hentry : localFrame.relocate pre.length s.elapsed=s := by
    change {s with pc:=pre.length}=s
    rw [←post.pc_eq]
  rw [hentry] at hrel
  refine ⟨steps,r.relocate pre.length elapsed,hsteps,hrel,rp.relocate pre.length elapsed,?_⟩
  have hW : wordLength pre.length ≤ 8 := wordLength_mono hpre
  have overhead:=Nat.mul_le_mul hsteps (Nat.mul_le_mul_left 3 hW)
  have overheadW:=Nat.le_mul_of_pos_right (480000*Φ.S m) (wordLength_pos (1024*Φ.S m))
  change r.elapsed ≤ 0+20000000*Φ.S m*wordLength (1024*Φ.S m) at rcost
  change elapsed+0 ≤ s.elapsed+r.elapsed+steps*(3*wordLength pre.length) at hcost
  change elapsed ≤ _
  nlinarith only [rcost,hcost,overhead,overheadW]

/-- One fixed program compiles the complete source circuit from the actual ordinary source encoding. -/
theorem machineSteps_sourceCompiler (tail : Program) (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    ∃ steps result, steps ≤ 30000*Φ.S m ∧
      machineSteps (sourceCompilerPrefix++tail) o steps (initialState (problemEncoding Φ m k))=some result ∧
      SourceCompilerPost Φ m k m 1421 result ∧
      result.elapsed ≤ 30000000*Φ.S m*wordLength (1024*Φ.S m) := by
  obtain ⟨ns,s,hns,hs,sp,scost⟩:=machineSteps_compilerStart
    (relocateProgram 187 networkLayersPrefix++tail) o Φ m k hk
  obtain ⟨nt,t,hnt,ht,tp,tcost⟩:=machineSteps_sourceCompiler_finish compilerStartPrefix tail o Φ m k m s
    hk le_rfl (by omega) (by simpa only [compilerStartPrefix_length] using sp)
    (by rw [compilerStartPrefix_length]; decide)
  refine ⟨ns+nt,t,by omega,?_,?_,?_⟩
  · have hs' : machineSteps (sourceCompilerPrefix++tail) o ns (initialState (problemEncoding Φ m k))=some s := by
      simpa only [sourceCompilerPrefix,List.append_assoc] using hs
    rw [machineSteps_add,hs',Option.bind_some]
    simpa only [sourceCompilerPrefix,compilerStartPrefix_length,List.append_assoc] using ht
  · simpa only [compilerStartPrefix_length,Nat.reduceAdd] using tp
  · nlinarith only [scost,tcost]

/-- The counting source reserves its extra primaries before generating the same complete source circuit. -/
theorem machineSteps_countingSourceCompiler (tail : Program) (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    ∃ steps result, steps ≤ 30000*Φ.S m ∧
      machineSteps (countingSourceCompilerPrefix++tail) o steps (initialState (problemEncoding Φ m k))=some result ∧
      SourceCompilerPost Φ m k (m+k) 1422 result ∧
      result.elapsed ≤ 30000000*Φ.S m*wordLength (1024*Φ.S m) := by
  obtain ⟨ns,s,hns,hs,sp,scost⟩:=machineSteps_countingCompilerStart
    (relocateProgram 188 networkLayersPrefix++tail) o Φ m k hk
  obtain ⟨nt,t,hnt,ht,tp,tcost⟩:=machineSteps_sourceCompiler_finish countingCompilerStartPrefix tail o Φ m k (m+k) s
    hk (by omega) le_rfl (by simpa only [countingCompilerStartPrefix_length] using sp)
    (by rw [countingCompilerStartPrefix_length]; decide)
  refine ⟨ns+nt,t,by omega,?_,?_,?_⟩
  · have hs' : machineSteps (countingSourceCompilerPrefix++tail) o ns (initialState (problemEncoding Φ m k))=some s := by
      simpa only [countingSourceCompilerPrefix,List.append_assoc] using hs
    rw [machineSteps_add,hs',Option.bind_some]
    simpa only [countingSourceCompilerPrefix,countingCompilerStartPrefix_length,List.append_assoc] using ht
  · simpa only [countingCompilerStartPrefix_length,Nat.reduceAdd] using tp
  · nlinarith only [scost,tcost]

/-- Prescribed precision is computed by the actual prefix before the complete source traversal. -/
theorem machineSteps_prescribedSourceCompiler (tail : Program) (o : Oracle) (Φ : Network) (k : ℕ) :
    ∃ steps result, steps ≤ 30000*Φ.S (Φ.chosenPrecision k) ∧
      machineSteps (prescribedSourceCompilerPrefix++tail) o steps (initialState (prescribedProblemEncoding Φ k))=some result ∧
      SourceCompilerPost Φ (Φ.chosenPrecision k) k (Φ.chosenPrecision k+k) 1475 result ∧
      result.elapsed ≤ 30000000*Φ.S (Φ.chosenPrecision k)*wordLength (1024*Φ.S (Φ.chosenPrecision k)) := by
  have hk : k ≤ Φ.chosenPrecision k := by change k ≤ k+1+Nat.clog 2 Φ.R; omega
  obtain ⟨ns,s,hns,hs,sp,scost⟩:=machineSteps_prescribedCompilerStart
    (relocateProgram 241 networkLayersPrefix++tail) o Φ k
  obtain ⟨nt,t,hnt,ht,tp,tcost⟩:=machineSteps_sourceCompiler_finish prescribedCompilerStartPrefix tail o
    Φ (Φ.chosenPrecision k) k (Φ.chosenPrecision k+k) s hk (by omega) le_rfl
    (by simpa only [prescribedCompilerStartPrefix_length] using sp)
    (by rw [prescribedCompilerStartPrefix_length]; decide)
  refine ⟨ns+nt,t,by omega,?_,?_,?_⟩
  · have hs' : machineSteps (prescribedSourceCompilerPrefix++tail) o ns
        (initialState (prescribedProblemEncoding Φ k))=some s := by
      simpa only [prescribedSourceCompilerPrefix,List.append_assoc] using hs
    rw [machineSteps_add,hs',Option.bind_some]
    simpa only [prescribedSourceCompilerPrefix,prescribedCompilerStartPrefix_length,List.append_assoc] using ht
  · simpa only [prescribedCompilerStartPrefix_length,Nat.reduceAdd] using tp
  · nlinarith only [scost,tcost]

end Autoformalization.ReLUQuadrature
