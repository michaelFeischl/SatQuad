module

public import Autoformalization.ReLUQuadrature.MachineGridLaunchSource
public import Autoformalization.ReLUQuadrature.OutputSliceRecords

/-! Literal full source circuit records and ports at the physical compiler wire offset. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- The identity primary map leaves every numeric wire unchanged, including generated wires. -/
theorem spliceWireIndex_identity (m i : ℕ) :
    spliceWireIndex m m (fun j => j.val) i=i := by
  by_cases h : i<m
  · simp [spliceWireIndex,h]
  · simp only [spliceWireIndex,h,dite_false]
    omega

theorem Gate.spliceRecord_identity {m n : ℕ} (g : Gate n) :
    g.spliceRecord m (fun i : Fin m => i.val)=g.toRecord := by
  cases g <;> simp [spliceRecord,toRecord,spliceWireIndex_identity]

theorem GateChain.spliceRecords_identity {m n : ℕ} (c : GateChain m n) :
    c.spliceRecords m (fun i => i.val)=c.records := by
  induction c with
  | inputs => rfl
  | append prior gate ih => simp only [spliceRecords,records,ih,Gate.spliceRecord_identity]

namespace Network

/-- Grid padding emits one false gate even when every output selects a primary wire. -/
theorem gridInputPackedCircuit_spliceRecords (Φ : Network) (m N : ℕ)
    (wiring : Fin m → ℕ) :
    (Φ.gridInputPackedCircuit m).chain.spliceRecords N wiring=[⟨0,0,0⟩] := by
  rw [gridInputPackedCircuit,BooleanCircuit.compose_spliceRecords]
  simp only [BooleanCircuit.project,GateChain.spliceRecords,List.append_nil]
  rfl

theorem gridInputPackedCircuit_output_index (Φ : Network) (m N : ℕ) (hmN : m ≤ N)
    (i : Fin (((1 : ℕ+) : ℕ)*Φ.B m)) :
    spliceWireIndex m N (fun j => j.val) ((Φ.gridInputPackedCircuit m).outputs i).val=
      if i.val<Φ.B m-m then N else i.val-(Φ.B m-m) := by
  have h := Φ.gridInputPackedCircuit_splice_output m (GateChain.inputs : GateChain N N) hmN i
  rw [GateChain.splice_wire_val] at h
  exact h

/-- Exact evaluation records: the input false gate, then the complete literal network traversal. -/
theorem evaluationCircuit_spliceRecords (Φ : Network) (m k N : ℕ) (hk : k ≤ m) (hmN : m ≤ N) :
    (Φ.evaluationCircuit m k hk).chain.spliceRecords N (fun i => i.val)=
      [⟨0,0,0⟩]++(Φ.layers.circuit Φ.f.val m (Φ.B m)).chain.spliceRecords (N+1)
        (fun i => if i.val<Φ.B m-m then N else i.val-(Φ.B m-m)) := by
  rw [evaluationCircuit,BooleanCircuit.slice_compose_spliceRecords (Φ.numeratorCircuit m)
    k (m+Φ.depth*Φ.f.val) (by omega) (Φ.output_exponent_le_B m)]
  rw [numeratorCircuit,BooleanCircuit.compose_spliceRecords,
    gridInputPackedCircuit_spliceRecords,gridInputPackedCircuit_gateCount]
  simp only [gridInputPackedCircuit_output_index Φ m N hmN]

/-- Exact final source ports after the real grid padding, full network and output bit slice. -/
theorem evaluationCircuit_output_index (Φ : Network) (m k N : ℕ) (hk : k ≤ m) (hmN : m ≤ N)
    (i : Fin k) :
    spliceWireIndex m N (fun j => j.val) ((Φ.evaluationCircuit m k hk).outputs i).val=
      spliceWireIndex (((1 : ℕ+) : ℕ)*Φ.B m) (N+1)
        (fun j => if j.val<Φ.B m-m then N else j.val-(Φ.B m-m))
        ((Φ.layers.circuit Φ.f.val m (Φ.B m)).outputs
          ⟨Φ.B m-(m+Φ.depth*Φ.f.val)+i.val,
            by have := Φ.output_exponent_le_B m; have := i.isLt; omega⟩).val := by
  rw [evaluationCircuit,BooleanCircuit.slice_compose_output_index (Φ.numeratorCircuit m)
    k (m+Φ.depth*Φ.f.val) (by omega) (Φ.output_exponent_le_B m)]
  rw [numeratorCircuit,BooleanCircuit.compose_output_index,gridInputPackedCircuit_gateCount]
  simp only [gridInputPackedCircuit_output_index Φ m N hmN]

/-- The ordinary source circuit has precisely the records generated from its original primaries. -/
theorem evaluationCircuit_records (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    (Φ.evaluationCircuit m k hk).chain.records=
      [⟨0,0,0⟩]++(Φ.layers.circuit Φ.f.val m (Φ.B m)).chain.spliceRecords (m+1)
        (fun i => if i.val<Φ.B m-m then m else i.val-(Φ.B m-m)) := by
  rw [←GateChain.spliceRecords_identity]
  exact Φ.evaluationCircuit_spliceRecords m k m hk le_rfl

end Network
end Autoformalization.ReLUQuadrature
