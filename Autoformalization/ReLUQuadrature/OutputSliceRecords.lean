module

public import Autoformalization.ReLUQuadrature.ExactEvaluationCircuit
public import Autoformalization.ReLUQuadrature.BatchGateRecords

/-! The final source slice preserves the literal gate records and selects contiguous RAM ports. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace BooleanCircuit

theorem slice_compose_spliceRecords {m B : ℕ} (c : BooleanCircuit m B)
    (k d : ℕ) (hkd : k ≤ d) (hdB : d ≤ B) (N : ℕ) (wiring : Fin m → ℕ) :
    ((slice B k (d-k) (by omega)).compose c).chain.spliceRecords N wiring=
      c.chain.spliceRecords N wiring := by
  rw [compose_spliceRecords]
  simp [slice,project,GateChain.spliceRecords]

theorem slice_compose_output_index {m B : ℕ} (c : BooleanCircuit m B)
    (k d : ℕ) (hkd : k ≤ d) (hdB : d ≤ B) (N : ℕ) (wiring : Fin m → ℕ) (i : Fin k) :
    spliceWireIndex m N wiring (((slice B k (d-k) (by omega)).compose c).outputs i).val=
      spliceWireIndex m N wiring (c.outputs ⟨B-d+i.val,by have := i.isLt; omega⟩).val := by
  rw [compose_output_index]
  change spliceWireIndex B (N+c.gateCount)
    (fun j => spliceWireIndex m N wiring (c.outputs j).val)
    (⟨B-((d-k)+k)+i.val,by have := i.isLt; omega⟩ : Fin B).val=_
  rw [spliceWireIndex_primary]
  simp only [Nat.sub_add_cancel hkd]

/-- An existing full-word table also stores every selected output at the computed slice address. -/
theorem slice_compose_output_memory {m B : ℕ} (c : BooleanCircuit m B)
    (k d : ℕ) (hkd : k ≤ d) (hdB : d ≤ B) (N O : ℕ) (wiring : Fin m → ℕ)
    (memory : ℕ → ℕ)
    (hmem : ∀ i : Fin B, memory (O+i.val)=spliceWireIndex m N wiring (c.outputs i).val) :
    ∀ i : Fin k, memory (O+(B-d)+i.val)=
      spliceWireIndex m N wiring (((slice B k (d-k) (by omega)).compose c).outputs i).val := by
  intro i
  rw [slice_compose_output_index c k d hkd hdB N wiring i]
  simpa only [Nat.add_assoc] using hmem ⟨B-d+i.val,by have := i.isLt; omega⟩

end BooleanCircuit
end Autoformalization.ReLUQuadrature
