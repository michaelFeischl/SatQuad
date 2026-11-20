module

public import Autoformalization.ReLUQuadrature.CompilerMetadata
public import Autoformalization.ReLUQuadrature.MachineGridLaunchSource

/-! Actual source-byte compiler entry observations after emitting the grid-input circuit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Output observations: the network compiler receives real source parameters, metadata and grid references. -/
structure CompilerGridPost (Φ : Network) (m k N pc : ℕ) (s : MachineState) : Prop where
  pc_eq : s.pc=pc
  halted_eq : s.halted=false
  metadata_base_eq : s.memory 0=(Φ.compilerWorkspace m).metadata
  k_eq : s.memory 1=k
  p_eq : s.memory 2=Φ.p
  f_eq : s.memory 3=Φ.f.val
  parameter_eq : s.memory 15=32
  scale_eq : s.memory 17=m
  width_eq : s.memory 20=Φ.B m
  wire_eq : s.memory 8=N+1
  gate_pointer_eq : s.memory 12=(Φ.compilerWorkspace m).gates+3
  records_eq : ∀ i : Fin 3, s.memory ((Φ.compilerWorkspace m).gates+i.val)=0
  grid_eq : ∀ i : Fin (Φ.B m), s.memory ((Φ.compilerWorkspace m).inputWords+i.val)=
    if i.val<Φ.B m-m then N else i.val-(Φ.B m-m)
  metadata_eq : ∀ i : Fin 21, s.memory ((Φ.compilerWorkspace m).metadata+i.val)=
    (Φ.compilerMetadataWords m k)[i.val]'(by rw [Φ.compilerMetadataWords_length]; exact i.isLt)
  parameters_eq : ∀ i : Fin Φ.layers.parameterWords.length,
    s.memory (32+i.val)=Φ.layers.parameterWords[i.val]
  input_eq : s.input=[]
  answer_eq : s.answer=[]
  output_eq : s.outputRev=[]
  query_eq : s.queryRev=[]
  history_eq : s.queriesRev=[]

/-- The observed grid table is the exact source circuit's dependent output map. -/
theorem CompilerGridPost.source_ports {Φ : Network} {m k N pc : ℕ} {s : MachineState}
    (post : CompilerGridPost Φ m k N pc s) {P : ℕ} (base : GateChain P N) (hmN : m ≤ N)
    (i : Fin (((1 : ℕ+) : ℕ)*Φ.B m)) :
    s.memory ((Φ.compilerWorkspace m).inputWords+i.val)=
      ((base.splice (Φ.gridInputPackedCircuit m).chain (gridInputWiring m N hmN)).2
        ((Φ.gridInputPackedCircuit m).outputs i)).val := by
  rw [Φ.gridInputPackedCircuit_splice_output m base hmN i]
  exact post.grid_eq ⟨i.val,by simpa using i.isLt⟩

/-- The actual grid gate cells are exactly the source construction's three-word suffix. -/
theorem CompilerGridPost.source_records {Φ : Network} {m k N pc : ℕ} {s : MachineState}
    (post : CompilerGridPost Φ m k N pc s) {P : ℕ} (base : GateChain P N) (hmN : m ≤ N) :
    (base.splice (Φ.gridInputPackedCircuit m).chain (gridInputWiring m N hmN)).1.ramWords=
      base.ramWords++List.ofFn (fun i : Fin 3 => s.memory ((Φ.compilerWorkspace m).gates+i.val)) := by
  rw [Φ.gridInputPackedCircuit_splice_ramWords m base]
  congr 1
  have he : (fun i : Fin 3 => s.memory ((Φ.compilerWorkspace m).gates+i.val))=(fun _ : Fin 3 => 0) :=
    funext post.records_eq
  rw [he]
  rfl

end Autoformalization.ReLUQuadrature
