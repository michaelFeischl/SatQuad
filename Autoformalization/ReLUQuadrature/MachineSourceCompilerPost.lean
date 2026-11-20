module

public import Autoformalization.ReLUQuadrature.CompilerGridPost
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersPost
public import Autoformalization.ReLUQuadrature.CountingSourceCircuitRecords

/-! Exact source-byte compiler observations before output slicing and serialization. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Actual complete source circuit RAM and full numerator output ports, without a precision-proof parameter. -/
structure SourceCompilerPost (Φ : Network) (m k N pc : ℕ) (s : MachineState) : Prop where
  pc_eq : s.pc=pc
  halted_eq : s.halted=false
  metadata_base_eq : s.memory 0=(Φ.compilerWorkspace m).metadata
  parameter_eq : s.memory 15=32+Φ.layers.parameterWords.length
  scale_eq : s.memory 17=m+(Φ.depth-1)*Φ.f.val
  width_eq : s.memory 20=Φ.B m
  wire_eq : s.memory 8=N+(Φ.numeratorCircuit m).gateCount
  gate_pointer_eq : s.memory 12=(Φ.compilerWorkspace m).gates+3*(Φ.numeratorCircuit m).gateCount
  records_eq : ∀ i : Fin ((Φ.numeratorCircuit m).chain.spliceWords N (fun j => j.val)).length,
    s.memory ((Φ.compilerWorkspace m).gates+i.val)=
      ((Φ.numeratorCircuit m).chain.spliceWords N (fun j => j.val))[i.val]
  outputs_eq : ∀ i : Fin (Φ.B m), s.memory ((Φ.compilerWorkspace m).outputWords+i.val)=
    spliceWireIndex m N (fun j => j.val) ((Φ.numeratorCircuit m).outputs i).val
  metadata_eq : ∀ i : Fin 21, s.memory ((Φ.compilerWorkspace m).metadata+i.val)=
    (Φ.compilerMetadataWords m k)[i.val]'(by rw [Φ.compilerMetadataWords_length]; exact i.isLt)
  parameters_eq : ∀ i : Fin Φ.layers.parameterWords.length,
    s.memory (32+i.val)=Φ.layers.parameterWords[i.val]
  input_eq : s.input=[]
  answer_eq : s.answer=[]
  output_eq : s.outputRev=[]
  query_eq : s.queryRev=[]
  history_eq : s.queriesRev=[]

/-- Prefix relocation preserves every source observation except its explicitly shifted PC. -/
theorem SourceCompilerPost.relocate {Φ : Network} {m k N pc : ℕ} {s : MachineState}
    (post : SourceCompilerPost Φ m k N pc s) (offset elapsed : ℕ) :
    SourceCompilerPost Φ m k N (offset+pc) (s.relocate offset elapsed) := by
  refine ⟨?_,post.halted_eq,post.metadata_base_eq,post.parameter_eq,post.scale_eq,post.width_eq,
    post.wire_eq,post.gate_pointer_eq,post.records_eq,post.outputs_eq,post.metadata_eq,
    post.parameters_eq,post.input_eq,post.answer_eq,post.output_eq,post.query_eq,post.history_eq⟩
  change offset+s.pc=offset+pc
  rw [post.pc_eq]

/-- Exact list-valued source characterization, using the actually generated cells. -/
theorem SourceCompilerPost.source_records {Φ : Network} {m k N pc : ℕ} {s : MachineState}
    (post : SourceCompilerPost Φ m k N pc s) {I : ℕ} (base : GateChain I N) (hmN : m ≤ N) :
    (base.splice (Φ.numeratorCircuit m).chain (gridInputWiring m N hmN)).1.ramWords=
      base.ramWords++List.ofFn (fun i : Fin ((Φ.numeratorCircuit m).chain.spliceWords N (fun j => j.val)).length =>
        s.memory ((Φ.compilerWorkspace m).gates+i.val)) := by
  rw [GateChain.splice_ramWords_eq]
  have h : (fun i : Fin ((Φ.numeratorCircuit m).chain.spliceWords N (fun j => j.val)).length =>
      s.memory ((Φ.compilerWorkspace m).gates+i.val))=
    (fun i => ((Φ.numeratorCircuit m).chain.spliceWords N (fun j => j.val))[i.val]) := funext post.records_eq
  rw [h,List.ofFn_getElem]
  rfl

/-- The same full-word table exposes every source evaluation output bit at its literal slice offset. -/
theorem SourceCompilerPost.evaluation_ports {Φ : Network} {m k N pc : ℕ} {s : MachineState}
    (post : SourceCompilerPost Φ m k N pc s) (hk : k ≤ m) (i : Fin k) :
    s.memory ((Φ.compilerWorkspace m).outputWords+(Φ.B m-(m+Φ.depth*Φ.f.val))+i.val)=
      spliceWireIndex m N (fun j => j.val) ((Φ.evaluationCircuit m k hk).outputs i).val := by
  rw [Network.evaluationCircuit,BooleanCircuit.slice_compose_output_index (Φ.numeratorCircuit m)
    k (m+Φ.depth*Φ.f.val) (by omega) (Φ.output_exponent_le_B m)]
  simpa only [Nat.add_assoc] using post.outputs_eq
    ⟨Φ.B m-(m+Φ.depth*Φ.f.val)+i.val,by have := Φ.output_exponent_le_B m; have := i.isLt; omega⟩

/-- At ordinary primary count, the actual RAM is the literal evaluation circuit's entire RAM list. -/
theorem SourceCompilerPost.evaluation_records {Φ : Network} {m k pc : ℕ} {s : MachineState}
    (post : SourceCompilerPost Φ m k m pc s) (hk : k ≤ m) :
    (Φ.evaluationCircuit m k hk).chain.ramWords=
      List.ofFn (fun i : Fin ((Φ.numeratorCircuit m).chain.spliceWords m (fun j => j.val)).length =>
        s.memory ((Φ.compilerWorkspace m).gates+i.val)) := by
  have h : (fun i : Fin ((Φ.numeratorCircuit m).chain.spliceWords m (fun j => j.val)).length =>
      s.memory ((Φ.compilerWorkspace m).gates+i.val))=
    (fun i => ((Φ.numeratorCircuit m).chain.spliceWords m (fun j => j.val))[i.val]) := funext post.records_eq
  rw [h,List.ofFn_getElem]
  change (Φ.numeratorCircuit m).chain.ramWords=_
  simp only [GateChain.ramWords,GateChain.spliceWords,GateChain.spliceRecords_identity]

/-- Reserving the threshold primaries produces the existing lifted source circuit, with no alternate witness. -/
theorem SourceCompilerPost.counting_records {Φ : Network} {m k pc : ℕ} {s : MachineState}
    (post : SourceCompilerPost Φ m k (m+k) pc s) (hk : k ≤ m) :
    (Φ.evaluationCircuit m k hk).thresholdLifted.chain.ramWords=
      List.ofFn (fun i : Fin ((Φ.numeratorCircuit m).chain.spliceWords (m+k) (fun j => j.val)).length =>
        s.memory ((Φ.compilerWorkspace m).gates+i.val)) := by
  unfold GateChain.ramWords
  rw [BooleanCircuit.thresholdLifted_records]
  have h : (fun i : Fin ((Φ.numeratorCircuit m).chain.spliceWords (m+k) (fun j => j.val)).length =>
      s.memory ((Φ.compilerWorkspace m).gates+i.val))=
    (fun i => ((Φ.numeratorCircuit m).chain.spliceWords (m+k) (fun j => j.val))[i.val]) := funext post.records_eq
  rw [h,List.ofFn_getElem]
  rfl

theorem SourceCompilerPost.counting_ports {Φ : Network} {m k pc : ℕ} {s : MachineState}
    (post : SourceCompilerPost Φ m k (m+k) pc s) (hk : k ≤ m) (i : Fin k) :
    s.memory ((Φ.compilerWorkspace m).outputWords+(Φ.B m-(m+Φ.depth*Φ.f.val))+i.val)=
      ((Φ.evaluationCircuit m k hk).thresholdLifted.outputs i).val := by
  rw [BooleanCircuit.thresholdLifted_output_val]
  exact post.evaluation_ports hk i

end Autoformalization.ReLUQuadrature
