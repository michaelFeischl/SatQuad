module

public import Autoformalization.ReLUQuadrature.Comparator
public import Autoformalization.ReLUQuadrature.WordGateRecords

/-! Literal NOT/full-adder records and low-first construction of the source comparator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- After no cell retain the incoming carry; each real cell ends at its seventeenth gate. -/
def compareCarryIndex (k n carry : ℕ) : ℕ := if k=0 then carry else n+17*k-1

@[simp] theorem compareCarryIndex_zero (n carry : ℕ) : compareCarryIndex 0 n carry=carry := rfl
@[simp] theorem compareCarryIndex_succ (k n carry : ℕ) : compareCarryIndex (k+1) n carry=n+17*k+16 := by
  simp [compareCarryIndex]
  omega

/-- Actual lower cells first, followed by the cell for the current most significant bits. -/
def compareRecordList : (k : ℕ) → ℕ → (Fin k → ℕ) → (Fin k → ℕ) → ℕ → List GateRecord
  | 0,_,_,_,_ => []
  | k+1,n,left,right,carry =>
      compareRecordList k n (fun i => left i.succ) (fun i => right i.succ) carry ++
        BooleanCircuit.headCompareCell.chain.spliceRecords (n+17*k)
          ![left 0,right 0,compareCarryIndex k n carry]

namespace BooleanCircuit

theorem headCompareCell_spliceRecords (n : ℕ) (wiring : Fin 3 → ℕ) :
    headCompareCell.chain.spliceRecords n wiring=
      [⟨1,wiring 0,0⟩] ++ fullAdder.chain.spliceRecords (n+1) ![n,wiring 1,wiring 2] := by
  change (invertFirst.chain.splice fullAdder.chain invertFirst.outputs).1.spliceRecords n wiring=_
  rw [GateChain.splice_spliceRecords]
  have hm : (fun j => spliceWireIndex 3 n wiring (invertFirst.outputs j).val)=![n,wiring 1,wiring 2] := by
    funext j
    fin_cases j <;> simp [invertFirst,spliceWireIndex]
  rw [hm]
  rfl

theorem headCompareCell_output_index (n : ℕ) (wiring : Fin 3 → ℕ) :
    spliceWireIndex 3 n wiring (headCompareCell.outputs 0).val=n+16 := by
  change spliceWireIndex 3 n wiring
    ((invertFirst.chain.splice fullAdder.chain invertFirst.outputs).2 (fullAdder.outputs 1)).val=_
  rw [GateChain.splice_spliceWireIndex]
  simp [fullAdder,spliceWireIndex,invertFirst,GateChain.gateCount]

theorem comparisonTail_spliceRecords {k : ℕ} (c : BooleanCircuit (k+k) 1)
    (n : ℕ) (wiring : Fin ((k+1)+(k+1)) → ℕ) :
    (c.compose (project (tailInputWiring k))).chain.spliceRecords n wiring=
      c.chain.spliceRecords n (fun i => wiring (tailInputWiring k i)) := by
  change (GateChain.inputs.splice c.chain (tailInputWiring k)).1.spliceRecords n wiring=_
  rw [GateChain.splice_spliceRecords]
  simp only [GateChain.spliceRecords,GateChain.gateCount,Nat.add_zero,List.nil_append,spliceWireIndex_primary]

theorem comparisonTail_output_index {k : ℕ} (c : BooleanCircuit (k+k) 1)
    (n : ℕ) (wiring : Fin ((k+1)+(k+1)) → ℕ) :
    spliceWireIndex ((k+1)+(k+1)) n wiring ((c.compose (project (tailInputWiring k))).outputs 0).val=
      spliceWireIndex (k+k) n (fun i => wiring (tailInputWiring k i)) (c.outputs 0).val := by
  change spliceWireIndex ((k+1)+(k+1)) n wiring
    ((GateChain.inputs.splice c.chain (tailInputWiring k)).2 (c.outputs 0)).val=_
  rw [GateChain.splice_spliceWireIndex]
  simp only [GateChain.gateCount,Nat.add_zero,spliceWireIndex_primary]

/-- All widths, including zero, expose exactly the last of the real source gate indices. -/
theorem lessThanCircuit_output_index (k n : ℕ) (wiring : Fin (k+k) → ℕ) :
    spliceWireIndex (k+k) n wiring ((lessThanCircuit k).outputs 0).val=n+17*k := by
  cases k with
  | zero => simp [lessThanCircuit,ofGate,spliceWireIndex]
  | succ k =>
    let low := (lessThanCircuit k).compose (project (tailInputWiring k))
    let w : Fin 3 → Fin low.wires :=
      ![low.chain.inputWire ((0 : Fin (k+1)).castAdd (k+1)),
        low.chain.inputWire (Fin.natAdd (k+1) (0 : Fin (k+1))),low.outputs 0]
    change spliceWireIndex ((k+1)+(k+1)) n wiring
      ((low.chain.splice headCompareCell.chain w).2 (headCompareCell.outputs 0)).val=_
    rw [GateChain.splice_spliceWireIndex,headCompareCell_output_index]
    have hg : low.chain.gateCount=17*k+1 := by
      change low.gateCount=_
      dsimp only [low]
      rw [compose_gateCount,project_gateCount,zero_add,lessThanCircuit_gateCount]
    rw [hg]
    omega

theorem lessThanCircuit_succ_spliceRecords (k n : ℕ) (wiring : Fin ((k+1)+(k+1)) → ℕ) :
    (lessThanCircuit (k+1)).chain.spliceRecords n wiring=
      (lessThanCircuit k).chain.spliceRecords n (fun i => wiring (tailInputWiring k i)) ++
      headCompareCell.chain.spliceRecords (n+17*k+1)
        ![wiring ((0 : Fin (k+1)).castAdd (k+1)),
          wiring (Fin.natAdd (k+1) (0 : Fin (k+1))),n+17*k] := by
  let low := (lessThanCircuit k).compose (project (tailInputWiring k))
  let w : Fin 3 → Fin low.wires :=
    ![low.chain.inputWire ((0 : Fin (k+1)).castAdd (k+1)),
      low.chain.inputWire (Fin.natAdd (k+1) (0 : Fin (k+1))),low.outputs 0]
  change (low.chain.splice headCompareCell.chain w).1.spliceRecords n wiring=_
  rw [GateChain.splice_spliceRecords]
  have hg : low.chain.gateCount=17*k+1 := by
    change low.gateCount=_
    dsimp only [low]
    rw [compose_gateCount,project_gateCount,zero_add,lessThanCircuit_gateCount]
  have hm : (fun j => spliceWireIndex ((k+1)+(k+1)) n wiring (w j).val)=
      ![wiring ((0 : Fin (k+1)).castAdd (k+1)),
        wiring (Fin.natAdd (k+1) (0 : Fin (k+1))),n+17*k] := by
    funext j
    fin_cases j
    · change spliceWireIndex _ n wiring (low.chain.inputWire ((0 : Fin (k+1)).castAdd (k+1))).val=_
      rw [GateChain.inputWire_val,spliceWireIndex_primary]
      rfl
    · change spliceWireIndex _ n wiring (low.chain.inputWire (Fin.natAdd (k+1) (0 : Fin (k+1)))).val=_
      rw [GateChain.inputWire_val,spliceWireIndex_primary]
      rfl
    · change spliceWireIndex _ n wiring (low.outputs 0).val=n+17*k
      exact (comparisonTail_output_index (lessThanCircuit k) n wiring).trans
        (lessThanCircuit_output_index k n _)
  rw [hg,hm]
  change ((lessThanCircuit k).compose (project (tailInputWiring k))).chain.spliceRecords n wiring ++ _=_
  rw [comparisonTail_spliceRecords,Nat.add_assoc]

theorem lessThanCircuit_spliceRecords (k n : ℕ) (wiring : Fin (k+k) → ℕ) :
    (lessThanCircuit k).chain.spliceRecords n wiring=
      [⟨0,0,0⟩] ++ compareRecordList k (n+1)
        (fun i => wiring (i.castAdd k)) (fun i => wiring (i.natAdd k)) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lessThanCircuit_succ_spliceRecords,ih,compareRecordList]
    simp only [tailInputWiring,Fin.addCases_left,Fin.addCases_right,List.append_assoc]
    have hn : n+17*k+1=n+1+17*k := by omega
    have hc : compareCarryIndex k (n+1) n=n+17*k := by
      unfold compareCarryIndex
      split <;> omega
    rw [hn,hc]

end BooleanCircuit

theorem compareRecordList_length (k n : ℕ) (left right : Fin k → ℕ) (carry : ℕ) :
    (compareRecordList k n left right carry).length=17*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [compareRecordList,List.length_append,ih,GateChain.spliceRecords_length]
    change 17*k+17=17*(k+1)
    omega

theorem compareRecordList_words_length (k n : ℕ) (left right : Fin k → ℕ) (carry : ℕ) :
    ((compareRecordList k n left right carry).flatMap GateRecord.words).length=51*k := by
  have h (rs : List GateRecord) : (rs.flatMap GateRecord.words).length=3*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [List.flatMap_cons,GateRecord.words_length,ih]; omega
  rw [h,compareRecordList_length]
  omega

theorem GateChain.splice_lessThanCircuit_ramWords {m n : ℕ} (base : GateChain m n)
    (k : ℕ) (wiring : Fin (k+k) → Fin n) :
    (base.splice (BooleanCircuit.lessThanCircuit k).chain wiring).1.ramWords=
      base.ramWords ++ ([0,0,0] ++ (compareRecordList k (n+1)
        (fun i => (wiring (i.castAdd k)).val) (fun i => (wiring (i.natAdd k)).val) n).flatMap GateRecord.words) := by
  unfold GateChain.ramWords
  rw [GateChain.splice_records,BooleanCircuit.lessThanCircuit_spliceRecords,
    List.flatMap_append,List.flatMap_append]
  rfl

theorem GateChain.splice_lessThanCircuit_output {m n : ℕ} (base : GateChain m n)
    (k : ℕ) (wiring : Fin (k+k) → Fin n) :
    ((base.splice (BooleanCircuit.lessThanCircuit k).chain wiring).2
      ((BooleanCircuit.lessThanCircuit k).outputs 0)).val=n+17*k := by
  rw [GateChain.splice_wire_val,BooleanCircuit.lessThanCircuit_output_index]

end Autoformalization.ReLUQuadrature
