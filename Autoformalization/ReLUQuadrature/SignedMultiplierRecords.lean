module

public import Autoformalization.ReLUQuadrature.SignedMultiplier
public import Autoformalization.ReLUQuadrature.NegateGateRecords

/-! Exact record suffix and physical ports for the existing signed multiplication circuit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

namespace GateChain

theorem splice_negate_after_records {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) :
    (base.splice ((BooleanCircuit.negateWord B).compose c).chain wiring).1.records =
      (base.splice c.chain wiring).1.records ++
        negateRecordList B (n+c.gateCount)
          (fun i => ((base.splice c.chain wiring).2 (c.outputs i)).val) := by
  simp_rw [splice_wire_val]
  rw [splice_records, splice_records]
  change base.records ++ (c.chain.splice (BooleanCircuit.negateWord B).chain c.outputs).1.spliceRecords
    n (fun i => (wiring i).val) = _
  rw [splice_spliceRecords, BooleanCircuit.negateWord_spliceRecords]
  simp only [List.append_assoc]
  rfl

theorem splice_negate_after_ramWords {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) :
    (base.splice ((BooleanCircuit.negateWord B).compose c).chain wiring).1.ramWords =
      (base.splice c.chain wiring).1.ramWords ++
        negateWordRecords B (n+c.gateCount)
          (fun i => ((base.splice c.chain wiring).2 (c.outputs i)).val) := by
  unfold ramWords
  rw [splice_negate_after_records, List.flatMap_append]
  rfl

theorem splice_negate_after_output {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) (i : Fin B) :
    ((base.splice ((BooleanCircuit.negateWord B).compose c).chain wiring).2
      (((BooleanCircuit.negateWord B).compose c).outputs i)).val =
      n+c.gateCount+B+3+16*(B-1-i.val)+13 := by
  rw [splice_wire_val]
  change spliceWireIndex B n (fun j => (wiring j).val)
    ((c.chain.splice (BooleanCircuit.negateWord B).chain c.outputs).2
      ((BooleanCircuit.negateWord B).outputs i)).val = _
  rw [splice_spliceWireIndex, BooleanCircuit.negateWord_output_index]
  rfl

theorem splice_circuit_ramWords_length {m n B K : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B K) (wiring : Fin B → Fin n) :
    (base.splice c.chain wiring).1.ramWords.length = base.ramWords.length+3*c.gateCount := by
  rw [ramWords_length, splice_gateCount, ramWords_length]
  change 3*(base.gateCount+c.chain.gateCount)=3*base.gateCount+3*c.chain.gateCount
  omega

end GateChain
end Autoformalization.ReLUQuadrature
