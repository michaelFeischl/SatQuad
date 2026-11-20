module

public import Autoformalization.ReLUQuadrature.ConstantCircuit
public import Autoformalization.ReLUQuadrature.WordArithmetic
public import Autoformalization.ReLUQuadrature.RippleRecords

/-! Exact source records and wire references for shared constants and the false-carry word adder. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace BooleanCircuit

/-- Shared constants always append both gates, even when there are no output bits. -/
theorem constBits_spliceRecords (k B n : ℕ) (value : Fin B → Bool) (wiring : Fin k → ℕ) :
    (constBits k B value).chain.spliceRecords n wiring = [⟨0,0,0⟩,⟨0,1,0⟩] := rfl

theorem constBits_output_index (k B n : ℕ) (value : Fin B → Bool)
    (wiring : Fin k → ℕ) (i : Fin B) :
    spliceWireIndex k n wiring ((constBits k B value).outputs i).val = n+(value i).toNat := by
  cases hv : value i <;> simp [constBits, hv, spliceWireIndex]

/-- The carry-preparation circuit appends one actual false gate. -/
theorem appendFalseCarry_spliceRecords (B n : ℕ) (wiring : Fin (B+B) → ℕ) :
    (appendFalseCarry B).chain.spliceRecords n wiring = [⟨0,0,0⟩] := rfl

theorem appendFalseCarry_output_index (B n : ℕ) (wiring : Fin (B+B) → ℕ)
    (i : Fin (B+B+1)) :
    spliceWireIndex (B+B) n wiring ((appendFalseCarry B).outputs i).val =
      Fin.lastCases n wiring i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [appendFalseCarry, spliceWireIndex]
  · simp [appendFalseCarry, spliceWireIndex, j.isLt]

/-- Projection discards the carry output without changing the actual appended source chain. -/
theorem addWords_chain (B : ℕ) :
    (addWords B).chain = ((appendFalseCarry B).chain.splice (rippleAdder B).chain
      (appendFalseCarry B).outputs).1 := rfl

/-- Exact physical sequence: one false carry gate, then the existing low-first ripple records. -/
theorem addWords_spliceRecords (B n : ℕ) (wiring : Fin (B+B) → ℕ) :
    (addWords B).chain.spliceRecords n wiring =
      [⟨0,0,0⟩] ++ rippleRecordList B (n+1)
        (fun i => wiring (i.castAdd B)) (fun i => wiring (i.natAdd B)) n := by
  change ((appendFalseCarry B).chain.splice (rippleAdder B).chain
    (appendFalseCarry B).outputs).1.spliceRecords n wiring = _
  rw [GateChain.splice_spliceRecords, appendFalseCarry_spliceRecords]
  have hw : (fun j => spliceWireIndex (B+B) n wiring ((appendFalseCarry B).outputs j).val) =
      Fin.lastCases n wiring := by funext j; exact appendFalseCarry_output_index B n wiring j
  rw [hw, rippleAdder_spliceRecords]
  simp only [appendFalseCarry, GateChain.gateCount, rippleLeftWire, rippleRightWire,
    Fin.lastCases_castSucc, Fin.lastCases_last]

/-- The source output projection selects the existing ripple sum wires. -/
theorem addWords_output_index (B n : ℕ) (wiring : Fin (B+B) → ℕ) (i : Fin B) :
    spliceWireIndex (B+B) n wiring ((addWords B).outputs i).val =
      n+1+16*(B-1-i.val)+13 := by
  change spliceWireIndex (B+B) n wiring
    (((appendFalseCarry B).chain.splice (rippleAdder B).chain (appendFalseCarry B).outputs).2
      ((rippleAdder B).outputs i.castSucc)).val = _
  rw [GateChain.splice_spliceWireIndex, rippleAdder_sum_index]
  rfl

end BooleanCircuit

namespace GateChain

theorem splice_constBits_records {m n k : ℕ} (base : GateChain m n) (B : ℕ)
    (value : Fin B → Bool) (wiring : Fin k → Fin n) :
    (base.splice (BooleanCircuit.constBits k B value).chain wiring).1.records =
      base.records ++ [⟨0,0,0⟩,⟨0,1,0⟩] := by
  rw [splice_records, BooleanCircuit.constBits_spliceRecords]

theorem splice_constBits_ramWords {m n k : ℕ} (base : GateChain m n) (B : ℕ)
    (value : Fin B → Bool) (wiring : Fin k → Fin n) :
    (base.splice (BooleanCircuit.constBits k B value).chain wiring).1.ramWords =
      base.ramWords ++ [0,0,0,0,1,0] := by
  unfold ramWords
  rw [splice_constBits_records, List.flatMap_append]
  rfl

theorem splice_constBits_output {m n k : ℕ} (base : GateChain m n) (B : ℕ)
    (value : Fin B → Bool) (wiring : Fin k → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.constBits k B value).chain wiring).2
      ((BooleanCircuit.constBits k B value).outputs i)).val = n+(value i).toNat := by
  rw [splice_wire_val, BooleanCircuit.constBits_output_index]

theorem splice_appendFalseCarry_records {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B+B) → Fin n) :
    (base.splice (BooleanCircuit.appendFalseCarry B).chain wiring).1.records =
      base.records ++ [⟨0,0,0⟩] := by
  rw [splice_records, BooleanCircuit.appendFalseCarry_spliceRecords]

theorem splice_appendFalseCarry_ramWords {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B+B) → Fin n) :
    (base.splice (BooleanCircuit.appendFalseCarry B).chain wiring).1.ramWords =
      base.ramWords ++ [0,0,0] := by
  unfold ramWords
  rw [splice_appendFalseCarry_records, List.flatMap_append]
  rfl

theorem splice_appendFalseCarry_output {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B+B) → Fin n) (i : Fin (B+B+1)) :
    ((base.splice (BooleanCircuit.appendFalseCarry B).chain wiring).2
      ((BooleanCircuit.appendFalseCarry B).outputs i)).val =
      Fin.lastCases n (fun j => (wiring j).val) i := by
  rw [splice_wire_val, BooleanCircuit.appendFalseCarry_output_index]

theorem splice_addWords_records {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B+B) → Fin n) :
    (base.splice (BooleanCircuit.addWords B).chain wiring).1.records =
      base.records ++ ([⟨0,0,0⟩] ++ rippleRecordList B (n+1)
        (fun i => (wiring (i.castAdd B)).val) (fun i => (wiring (i.natAdd B)).val) n) := by
  rw [splice_records, BooleanCircuit.addWords_spliceRecords]

theorem splice_addWords_ramWords {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B+B) → Fin n) :
    (base.splice (BooleanCircuit.addWords B).chain wiring).1.ramWords =
      base.ramWords ++ ([0,0,0] ++ (rippleRecordList B (n+1)
        (fun i => (wiring (i.castAdd B)).val) (fun i => (wiring (i.natAdd B)).val) n).flatMap GateRecord.words) := by
  unfold ramWords
  rw [splice_addWords_records, List.flatMap_append, List.flatMap_append]
  rfl

theorem splice_addWords_output {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B+B) → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.addWords B).chain wiring).2
      ((BooleanCircuit.addWords B).outputs i)).val = n+1+16*(B-1-i.val)+13 := by
  rw [splice_wire_val, BooleanCircuit.addWords_output_index]

end GateChain
end Autoformalization.ReLUQuadrature
