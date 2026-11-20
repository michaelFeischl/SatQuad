module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersWordRecords
public import Autoformalization.ReLUQuadrature.CompilerWorkspace
public import Autoformalization.ReLUQuadrature.MachineExecution

/-! Output observations of the literal complete network-layer traversal. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Only proved outputs: exact source records/ports, controls, streams and protected old RAM. -/
structure NetworkLayersPost {p n : ℕ+} (before after : MachineState) (layers : Layers p n)
    (f q B N E P W G : ℕ) (wiring : Fin ((n : ℕ)*B) → ℕ) : Prop where
  pc_eq : after.pc=1234
  halted_eq : after.halted=false
  metadata_eq : after.memory 0=E
  next_eq : after.memory 15=P+layers.parameterWords.length
  scale_eq : after.memory 17=q+(layers.depth-1)*f
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+(layers.circuit f q B).gateCount
  gate_pointer_eq : after.memory 12=G+3*(layers.circuit f q B).gateCount
  records_eq : ∀ i : Fin ((layers.circuit f q B).chain.spliceWords N wiring).length,
    after.memory (G+i.val)=((layers.circuit f q B).chain.spliceWords N wiring)[i.val]
  outputs_eq : ∀ i : Fin B,
    after.memory ((compilerWorkspace E W B p).outputWords+i.val)=
      spliceWireIndex ((n : ℕ)*B) N wiring ((layers.circuit f q B).outputs i).val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, (a=0 ∨ 32≤a) → (a<E+32 ∨ E+54≤a) →
    (a<(compilerWorkspace E W B p).inputWords ∨ (compilerWorkspace E W B p).gates≤a) →
    (a<G ∨ G+3*(layers.circuit f q B).gateCount≤a) → after.memory a=before.memory a

/-- Exact source list characterization for any genuine old circuit prefix. -/
theorem NetworkLayersPost.source_records {p n : ℕ+} {before after : MachineState}
    {layers : Layers p n} {f q B N E P W G : ℕ} {wiring : Fin ((n : ℕ)*B) → Fin N}
    (post : NetworkLayersPost before after layers f q B N E P W G (fun i => (wiring i).val))
    {I : ℕ} (base : GateChain I N) :
    (base.splice (layers.circuit f q B).chain wiring).1.ramWords=
      base.ramWords++List.ofFn (fun i : Fin ((layers.circuit f q B).chain.spliceWords N (fun j => (wiring j).val)).length =>
        after.memory (G+i.val)) := by
  rw [GateChain.splice_ramWords_eq]
  congr 1
  have h : (fun i : Fin ((layers.circuit f q B).chain.spliceWords N (fun j => (wiring j).val)).length =>
      after.memory (G+i.val))=(fun i => ((layers.circuit f q B).chain.spliceWords N (fun j => (wiring j).val))[i.val]) :=
    funext post.records_eq
  rw [h,List.ofFn_getElem]

theorem NetworkLayersPost.source_ports {p n : ℕ+} {before after : MachineState}
    {layers : Layers p n} {f q B N E P W G : ℕ} {wiring : Fin ((n : ℕ)*B) → Fin N}
    (post : NetworkLayersPost before after layers f q B N E P W G (fun i => (wiring i).val))
    {I : ℕ} (base : GateChain I N) (i : Fin B) :
    after.memory ((compilerWorkspace E W B p).outputWords+i.val)=
      ((base.splice (layers.circuit f q B).chain wiring).2 ((layers.circuit f q B).outputs i)).val := by
  rw [GateChain.splice_wire_val]
  exact post.outputs_eq i

end Autoformalization.ReLUQuadrature
