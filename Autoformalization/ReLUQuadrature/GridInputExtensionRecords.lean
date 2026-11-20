module

public import Autoformalization.ReLUQuadrature.GridInputRecords
public import Autoformalization.ReLUQuadrature.SpliceRecords

/-! Exact source padding records inside an arbitrary existing circuit, preserving extra primary inputs. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The original grid ports retain their physical indices among all existing wires. -/
def gridInputWiring (m N : ℕ) (h : m ≤ N) : Fin m → Fin N :=
  fun i => ⟨i.val, i.isLt.trans_le h⟩

namespace GateChain

theorem splice_zeroPad_records {P N : ℕ} (base : GateChain P N)
    (m B : ℕ) (hmb : m ≤ B) (wiring : Fin m → Fin N) :
    (base.splice (BooleanCircuit.zeroPad m B hmb).chain wiring).1.records =
      base.records ++ [⟨0,0,0⟩] := by
  rw [splice_records]
  rfl

theorem splice_zeroPad_ramWords {P N : ℕ} (base : GateChain P N)
    (m B : ℕ) (hmb : m ≤ B) (wiring : Fin m → Fin N) :
    (base.splice (BooleanCircuit.zeroPad m B hmb).chain wiring).1.ramWords =
      base.ramWords ++ [0,0,0] := by
  unfold ramWords
  rw [splice_zeroPad_records, List.flatMap_append]
  rfl

theorem splice_zeroPad_initial_output {P N : ℕ} (base : GateChain P N)
    (m B : ℕ) (hmb : m ≤ B) (hmN : m ≤ N) (i : Fin B) :
    ((base.splice (BooleanCircuit.zeroPad m B hmb).chain (gridInputWiring m N hmN)).2
      ((BooleanCircuit.zeroPad m B hmb).outputs i)).val =
      if i.val < B-m then N else i.val-(B-m) := by
  rw [splice_wire_val, BooleanCircuit.zeroPad_output_index]
  by_cases hi : i.val < B-m
  · simp [hi, spliceWireIndex]
  · have hj : i.val-(B-m)<m := by omega
    simp [hi, spliceWireIndex, hj, gridInputWiring]

end GateChain
end Autoformalization.ReLUQuadrature
