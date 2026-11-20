module

public import Autoformalization.ReLUQuadrature.LayerGateRecords

/-! Exact physical record and port decomposition of the existing source Layers.circuit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Numeric ports of the literal affine splice on the original primary-wire map. -/
def networkAffineRefs {p n m : ℕ+} (layer : Layer p n m) (q B N : ℕ)
    (wiring : Fin ((n : ℕ)*B) → ℕ) : Fin ((m : ℕ)*B) → ℕ :=
  fun i => spliceWireIndex ((n : ℕ)*B) N wiring ((layer.circuit q B).outputs i).val

/-- Numeric ports after the complete literal ReLU batch, at the actual affine gate offset. -/
def networkReluRefs {p n m : ℕ+} (layer : Layer p n m) (q B N : ℕ)
    (wiring : Fin ((n : ℕ)*B) → ℕ) : Fin ((m : ℕ)*B) → ℕ :=
  fun i => spliceWireIndex ((m : ℕ)*B) (N+(layer.circuit q B).gateCount)
    (networkAffineRefs layer q B N wiring) ((BooleanCircuit.reluBatch m B).outputs i).val

theorem Layers.output_circuit_spliceRecords {p n : ℕ+} (layer : Layer p n 1) (f q B N : ℕ)
    (wiring : Fin ((n : ℕ)*B) → ℕ) :
    ((Layers.output layer).circuit f q B).chain.spliceRecords N wiring=
      (layer.circuit q B).chain.spliceRecords N wiring := by
  rw [Layers.circuit,BooleanCircuit.compose_spliceRecords]
  simp only [BooleanCircuit.project,GateChain.spliceRecords,List.append_nil]

theorem Layers.output_circuit_output_index {p n : ℕ+} (layer : Layer p n 1) (f q B N : ℕ)
    (wiring : Fin ((n : ℕ)*B) → ℕ) (i : Fin B) :
    spliceWireIndex ((n : ℕ)*B) N wiring (((Layers.output layer).circuit f q B).outputs i).val=
      networkAffineRefs layer q B N wiring (BooleanCircuit.wordWire (0 : Fin 1) i) := by
  rw [Layers.circuit,BooleanCircuit.compose_output_index]
  exact spliceWireIndex_primary _ _ _

theorem Layers.output_circuit_gateCount {p n : ℕ+} (layer : Layer p n 1) (f q B : ℕ) :
    ((Layers.output layer).circuit f q B).gateCount=(layer.circuit q B).gateCount := by
  rw [Layers.circuit,BooleanCircuit.compose_gateCount,BooleanCircuit.project_gateCount,Nat.add_zero]

theorem Layers.hidden_circuit_gateCount {p n width : ℕ+} (layer : Layer p n width)
    (tail : Layers p width) (f q B : ℕ) :
    ((Layers.hidden width layer tail).circuit f q B).gateCount=
      (layer.circuit q B).gateCount+(BooleanCircuit.reluBatch width B).gateCount+
        (tail.circuit f (q+f) B).gateCount := by
  simp only [Layers.circuit,BooleanCircuit.compose_gateCount]

theorem Layers.hidden_circuit_spliceRecords {p n width : ℕ+} (layer : Layer p n width)
    (tail : Layers p width) (f q B N : ℕ) (wiring : Fin ((n : ℕ)*B) → ℕ) :
    ((Layers.hidden width layer tail).circuit f q B).chain.spliceRecords N wiring=
      (layer.circuit q B).chain.spliceRecords N wiring ++
      (BooleanCircuit.reluBatch width B).chain.spliceRecords (N+(layer.circuit q B).gateCount)
        (networkAffineRefs layer q B N wiring) ++
      (tail.circuit f (q+f) B).chain.spliceRecords
        (N+(layer.circuit q B).gateCount+(BooleanCircuit.reluBatch width B).gateCount)
        (networkReluRefs layer q B N wiring) := by
  rw [Layers.circuit,BooleanCircuit.compose_spliceRecords,BooleanCircuit.compose_spliceRecords,
    BooleanCircuit.compose_gateCount]
  delta networkReluRefs networkAffineRefs
  simp only [BooleanCircuit.compose_output_index,List.append_assoc,Nat.add_assoc]

theorem Layers.hidden_circuit_output_index {p n width : ℕ+} (layer : Layer p n width)
    (tail : Layers p width) (f q B N : ℕ) (wiring : Fin ((n : ℕ)*B) → ℕ) (i : Fin B) :
    spliceWireIndex ((n : ℕ)*B) N wiring (((Layers.hidden width layer tail).circuit f q B).outputs i).val=
      spliceWireIndex ((width : ℕ)*B)
        (N+(layer.circuit q B).gateCount+(BooleanCircuit.reluBatch width B).gateCount)
        (networkReluRefs layer q B N wiring) ((tail.circuit f (q+f) B).outputs i).val := by
  rw [Layers.circuit,BooleanCircuit.compose_output_index,BooleanCircuit.compose_gateCount]
  delta networkReluRefs networkAffineRefs
  simp only [BooleanCircuit.compose_output_index,Nat.add_assoc]

end Autoformalization.ReLUQuadrature
