module

public import Autoformalization.ReLUQuadrature.MachineQuadratureCompilerBounds
public import Autoformalization.ReLUQuadrature.MachineSourceCompilerPost
public import Autoformalization.ReLUQuadrature.MachineEvaluationCompletion

/-! Actual final source slice, preserving all generated circuit records and compiler observations. -/

public section
namespace Autoformalization.ReLUQuadrature

theorem SourceCompilerPost.resetPC {Φ : Network} {m k N pc : ℕ} {s : MachineState}
    (post : SourceCompilerPost Φ m k N pc s) :
    SourceCompilerPost Φ m k N 0 {s with pc:=0} := by
  exact ⟨rfl,post.halted_eq,post.metadata_base_eq,post.parameter_eq,post.scale_eq,post.width_eq,
    post.wire_eq,post.gate_pointer_eq,post.records_eq,post.outputs_eq,post.metadata_eq,
    post.parameters_eq,post.input_eq,post.answer_eq,post.output_eq,post.query_eq,post.history_eq⟩

theorem SourceCompilerPost.counting_memory {Φ : Network} {m k pc : ℕ} {s : MachineState}
    (post : SourceCompilerPost Φ m k (m+k) pc s) (hk : k≤m)
    (i : ℕ) (hi : i<(Φ.evaluationCircuit m k hk).thresholdLifted.chain.ramWords.length) :
    s.memory ((Φ.compilerWorkspace m).gates+i)=
      (Φ.evaluationCircuit m k hk).thresholdLifted.chain.ramWords[i] := by
  have he := post.counting_records hk
  have hlen := congrArg List.length he
  simp only [List.length_ofFn] at hlen
  have hj : i<((Φ.numeratorCircuit m).chain.spliceWords (m+k) (fun j => j.val)).length := by omega
  have hv := congrArg (fun xs : List ℕ => xs[i]?) he
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj),
    List.getElem_ofFn] at hv
  exact (Option.some.inj hv).symm

/-- This internal boundary consumes a produced source postcondition and executes the real nine instructions. -/
theorem machineSteps_quadratureSourceSlice (tail : Program) (o : Oracle) (Φ : Network)
    (m k : ℕ) (hk : k≤m) (s : MachineState) (post : SourceCompilerPost Φ m k (m+k) 0 s) :
    ∃ r, machineSteps (outputSlicePrefix++tail) o 9 s=some r ∧
      SourceCompilerPost Φ m k (m+k) 9 r ∧
      r.memory 18=(Φ.compilerWorkspace m).outputWords+(Φ.B m-(m+Φ.depth*Φ.f.val)) ∧
      r.elapsed≤s.elapsed+200*wordLength (1024*Φ.S m) := by
  let a := Φ.compilerWorkspace m
  obtain ⟨hE,_,_,_,_,hO,hEC,hOC⟩ := Φ.quadratureCompiler_layout m k hk
  have hq := Φ.finalScale_add_fraction m
  have hfit := Φ.output_exponent_le_B m
  obtain ⟨r,hr,rpc,rh,r18,rports,rm,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_outputSlice_source (Φ.numeratorCircuit m) tail o s a.metadata Φ.f.val
      (m+(Φ.depth-1)*Φ.f.val) a.outputWords (m+k) k (1024*Φ.S m) (fun i => i.val)
      post.pc_eq post.halted_eq post.metadata_base_eq post.scale_eq post.width_eq hE hO
      (post.metadata_eq 3) (post.metadata_eq 9) (by omega) (by omega)
      (by dsimp only [a]; omega) hOC post.outputs_eq
  have kept (addr : ℕ) (ha : 32≤addr) : r.memory addr=s.memory addr :=
    rm addr (by omega) (by omega) (by omega)
  have hG : 32≤(Φ.compilerWorkspace m).gates := by
    have h := Φ.quadratureCompiler_layout m k hk
    dsimp only at h
    omega
  refine ⟨r,hr,?_,?_,rcost⟩
  · exact ⟨rpc,rh,(rm 0 (by decide) (by decide) (by decide)).trans post.metadata_base_eq,
      (rm 15 (by decide) (by decide) (by decide)).trans post.parameter_eq,
      (rm 17 (by decide) (by decide) (by decide)).trans post.scale_eq,
      (rm 20 (by decide) (by decide) (by decide)).trans post.width_eq,
      (rm 8 (by decide) (by decide) (by decide)).trans post.wire_eq,
      (rm 12 (by decide) (by decide) (by decide)).trans post.gate_pointer_eq,
      (fun i => (kept _ (by omega)).trans (post.records_eq i)),
      (fun i => (kept _ (by omega)).trans (post.outputs_eq i)),
      (fun i => (kept _ (by omega)).trans (post.metadata_eq i)),
      (fun i => (kept _ (by omega)).trans (post.parameters_eq i)),
      ri.trans post.input_eq,ra.trans post.answer_eq,ro.trans post.output_eq,
      rq.trans post.query_eq,rhist.trans post.history_eq⟩
  · simpa only [hq] using r18

end Autoformalization.ReLUQuadrature
