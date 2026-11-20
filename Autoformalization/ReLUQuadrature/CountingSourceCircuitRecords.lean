module

public import Autoformalization.ReLUQuadrature.SourceCircuitRecords
public import Autoformalization.ReLUQuadrature.MachineThresholdCompileRecords

/-! Exact existing evaluation circuit records after reserving the source threshold primary inputs. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace BooleanCircuit

theorem thresholdLifted_records {m k : ℕ} (c : BooleanCircuit m k) :
    c.thresholdLifted.chain.records=c.chain.spliceRecords (m+k) (fun i => i.val) := by
  rw [←GateChain.spliceRecords_identity,thresholdLifted,compose_project_spliceRecords]
  rfl

theorem thresholdLifted_output_val {m k : ℕ} (c : BooleanCircuit m k) (i : Fin k) :
    (c.thresholdLifted.outputs i).val=spliceWireIndex m (m+k) (fun j => j.val) (c.outputs i).val := by
  rw [←spliceWireIndex_identity (m+k) (c.thresholdLifted.outputs i).val,
    thresholdLifted,compose_project_output_index]
  rfl

end BooleanCircuit
namespace Network

theorem evaluationCircuit_thresholdLifted_records (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    (Φ.evaluationCircuit m k hk).thresholdLifted.chain.records=
      [⟨0,0,0⟩]++(Φ.layers.circuit Φ.f.val m (Φ.B m)).chain.spliceRecords (m+k+1)
        (fun i => if i.val<Φ.B m-m then m+k else i.val-(Φ.B m-m)) := by
  rw [BooleanCircuit.thresholdLifted_records]
  exact Φ.evaluationCircuit_spliceRecords m k (m+k) hk (by omega)

theorem evaluationCircuit_thresholdLifted_output_val (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (i : Fin k) :
    ((Φ.evaluationCircuit m k hk).thresholdLifted.outputs i).val=
      spliceWireIndex (((1 : ℕ+) : ℕ)*Φ.B m) (m+k+1)
        (fun j => if j.val<Φ.B m-m then m+k else j.val-(Φ.B m-m))
        ((Φ.layers.circuit Φ.f.val m (Φ.B m)).outputs
          ⟨Φ.B m-(m+Φ.depth*Φ.f.val)+i.val,
            by have := Φ.output_exponent_le_B m; have := i.isLt; omega⟩).val := by
  rw [BooleanCircuit.thresholdLifted_output_val]
  exact Φ.evaluationCircuit_output_index m k (m+k) hk (by omega) i

end Network
end Autoformalization.ReLUQuadrature
