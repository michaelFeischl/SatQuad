module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersWordRecords

/-! Actual finite source output references at the two hidden-stage physical offsets. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def networkAffineWiring {p n d : ℕ+} {N B : ℕ} (layer : Layer p n d) (q : ℕ)
    (wiring : Fin ((n : ℕ)*B) → Fin N) :
    Fin ((d : ℕ)*B) → Fin (N+(layer.circuit q B).gateCount) := fun i =>
  ((GateChain.inputs : GateChain N N).splice (layer.circuit q B).chain wiring).2
    ((layer.circuit q B).outputs i)

theorem networkAffineWiring_val {p n d : ℕ+} {N B : ℕ} (layer : Layer p n d) (q : ℕ)
    (wiring : Fin ((n : ℕ)*B) → Fin N) (i : Fin ((d : ℕ)*B)) :
    (networkAffineWiring layer q wiring i).val=networkAffineRefs layer q B N (fun j => (wiring j).val) i :=
  GateChain.splice_wire_val _ _ _ _

def networkReluWiring {p n d : ℕ+} {N B : ℕ} (layer : Layer p n d) (q : ℕ)
    (wiring : Fin ((n : ℕ)*B) → Fin N) :
    Fin ((d : ℕ)*B) → Fin (N+(layer.circuit q B).gateCount+(BooleanCircuit.reluBatch d B).gateCount) := fun i =>
  ((GateChain.inputs : GateChain (N+(layer.circuit q B).gateCount) (N+(layer.circuit q B).gateCount)).splice
    (BooleanCircuit.reluBatch d B).chain (networkAffineWiring layer q wiring)).2
      ((BooleanCircuit.reluBatch d B).outputs i)

theorem networkReluWiring_val {p n d : ℕ+} {N B : ℕ} (layer : Layer p n d) (q : ℕ)
    (wiring : Fin ((n : ℕ)*B) → Fin N) (i : Fin ((d : ℕ)*B)) :
    (networkReluWiring layer q wiring i).val=networkReluRefs layer q B N (fun j => (wiring j).val) i := by
  change (((GateChain.inputs : GateChain (N+(layer.circuit q B).gateCount)
    (N+(layer.circuit q B).gateCount)).splice (BooleanCircuit.reluBatch d B).chain
      (networkAffineWiring layer q wiring)).2 ((BooleanCircuit.reluBatch d B).outputs i)).val=_
  rw [GateChain.splice_wire_val]
  have h : (fun j => (networkAffineWiring layer q wiring j).val)=
      networkAffineRefs layer q B N (fun j => (wiring j).val) := funext (networkAffineWiring_val layer q wiring)
  rw [h]
  rfl

end Autoformalization.ReLUQuadrature
