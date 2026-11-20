module

public import Autoformalization.ReLUQuadrature.ConstantMultiplier
public import Autoformalization.ReLUQuadrature.RippleRecords

/-! Exact source records and output references for the existing constant multiplier. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The MSB word shift drops the first reference and uses the new false wire as LSB. -/
def shiftedWireIndex {B : ℕ} (zeroWire : ℕ) (previous : Fin B → ℕ) (i : Fin B) : ℕ :=
  if h : i.val+1 < B then previous ⟨i.val+1,h⟩ else zeroWire

namespace BooleanCircuit

theorem zeroWord_spliceRecords (B n : ℕ) (wiring : Fin B → ℕ) :
    (zeroWord B).chain.spliceRecords n wiring = [⟨0,0,0⟩] := rfl

theorem zeroWord_output_index (B n : ℕ) (wiring : Fin B → ℕ) (i : Fin B) :
    spliceWireIndex B n wiring ((zeroWord B).outputs i).val = n := by
  simp [zeroWord,spliceWireIndex]

theorem doubleWithZero_spliceRecords {B : ℕ} (c : BooleanCircuit B B)
    (n : ℕ) (wiring : Fin B → ℕ) :
    (doubleWithZero c).chain.spliceRecords n wiring =
      c.chain.spliceRecords n wiring ++ [⟨0,0,0⟩] := rfl

theorem doubleWithZero_gateCount {B : ℕ} (c : BooleanCircuit B B) :
    (doubleWithZero c).chain.gateCount = c.gateCount+1 := rfl

theorem nextWire_index {B : ℕ} (c : BooleanCircuit B B) (n : ℕ) (wiring : Fin B → ℕ) :
    spliceWireIndex B n wiring c.wires = n+c.gateCount := by
  have h := c.chain.wireCount_eq
  unfold spliceWireIndex
  rw [dite_eq_right (by omega)]
  change n+(c.wires-B)=n+c.chain.gateCount
  omega

theorem doubleWithZero_output_index {B : ℕ} (c : BooleanCircuit B B)
    (n : ℕ) (wiring : Fin B → ℕ) (i : Fin B) :
    spliceWireIndex B n wiring ((doubleWithZero c).outputs i.castSucc).val =
      shiftedWireIndex (n+c.gateCount)
        (fun j => spliceWireIndex B n wiring (c.outputs j).val) i := by
  simp only [doubleWithZero,Fin.lastCases_castSucc,shiftedWireIndex]
  split
  · rfl
  · exact nextWire_index c n wiring

theorem doubleWithZero_carry_index {B : ℕ} (c : BooleanCircuit B B)
    (n : ℕ) (wiring : Fin B → ℕ) :
    spliceWireIndex B n wiring ((doubleWithZero c).outputs (Fin.last B)).val = n+c.gateCount := by
  simpa only [doubleWithZero,Fin.lastCases_last,Fin.val_last] using nextWire_index c n wiring

/-- Exact adder wiring: original input, shifted previous result, and the same new false carry. -/
theorem multiplierWiring_index {B : ℕ} (c : BooleanCircuit B B)
    (n : ℕ) (wiring : Fin B → ℕ) :
    (fun j => spliceWireIndex B n wiring (multiplierWiring c j).val) =
      Fin.lastCases (n+c.gateCount) (Fin.addCases wiring
        (shiftedWireIndex (n+c.gateCount)
          (fun j => spliceWireIndex B n wiring (c.outputs j).val))) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa only [multiplierWiring,Fin.lastCases_last] using doubleWithZero_carry_index c n wiring
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp [multiplierWiring,GateChain.inputWire_val,spliceWireIndex,i.isLt]
    · simpa only [multiplierWiring,Fin.lastCases_castSucc,Fin.addCases_right] using
        doubleWithZero_output_index c n wiring i

/-- One false gate is always appended; only a true digit adds the existing ripple chain. -/
theorem multiplierStep_spliceRecords {B : ℕ} (bit : Bool) (c : BooleanCircuit B B)
    (n : ℕ) (wiring : Fin B → ℕ) :
    (multiplierStep bit c).chain.spliceRecords n wiring =
      c.chain.spliceRecords n wiring ++ [⟨0,0,0⟩] ++
        (if bit then rippleRecordList B (n+c.gateCount+1) wiring
          (shiftedWireIndex (n+c.gateCount)
            (fun j => spliceWireIndex B n wiring (c.outputs j).val)) (n+c.gateCount) else []) := by
  cases bit with
  | false =>
    change (doubleWithZero c).chain.spliceRecords n wiring = _
    simp only [Bool.false_eq_true,↓reduceIte,doubleWithZero_spliceRecords,List.append_nil]
  | true =>
    change ((doubleWithZero c).chain.splice (rippleAdder B).chain (multiplierWiring c)).1.spliceRecords n wiring = _
    rw [GateChain.splice_spliceRecords,doubleWithZero_spliceRecords,
      doubleWithZero_gateCount,multiplierWiring_index,rippleAdder_spliceRecords]
    simp only [rippleLeftWire,rippleRightWire,Fin.lastCases_castSucc,
      Fin.lastCases_last,Fin.addCases_left,Fin.addCases_right,Nat.add_assoc]
    rfl

theorem multiplierStep_output_index {B : ℕ} (bit : Bool) (c : BooleanCircuit B B)
    (n : ℕ) (wiring : Fin B → ℕ) (i : Fin B) :
    spliceWireIndex B n wiring ((multiplierStep bit c).outputs i).val =
      if bit then n+c.gateCount+1+16*(B-1-i.val)+13
      else shiftedWireIndex (n+c.gateCount)
        (fun j => spliceWireIndex B n wiring (c.outputs j).val) i := by
  cases bit with
  | false =>
    exact doubleWithZero_output_index c n wiring i
  | true =>
    change spliceWireIndex B n wiring
      (((doubleWithZero c).chain.splice (rippleAdder B).chain (multiplierWiring c)).2
        ((rippleAdder B).outputs i.castSucc)).val = _
    rw [GateChain.splice_spliceWireIndex,rippleAdder_sum_index,doubleWithZero_gateCount]
    simp only [Nat.add_assoc]
    rfl

/-- The low-first digit list is compiled recursively from its highest end. -/
theorem constantMultiplier_spliceRecords_cons (B n : ℕ) (bit : Bool) (rest : List Bool)
    (wiring : Fin B → ℕ) :
    (constantMultiplier B (bit::rest)).chain.spliceRecords n wiring =
      (constantMultiplier B rest).chain.spliceRecords n wiring ++ [⟨0,0,0⟩] ++
        (if bit then rippleRecordList B (n+(constantMultiplier B rest).gateCount+1) wiring
          (shiftedWireIndex (n+(constantMultiplier B rest).gateCount)
            (fun j => spliceWireIndex B n wiring ((constantMultiplier B rest).outputs j).val))
          (n+(constantMultiplier B rest).gateCount) else []) :=
  multiplierStep_spliceRecords bit (constantMultiplier B rest) n wiring

theorem constantMultiplier_output_index_cons (B n : ℕ) (bit : Bool) (rest : List Bool)
    (wiring : Fin B → ℕ) (i : Fin B) :
    spliceWireIndex B n wiring ((constantMultiplier B (bit::rest)).outputs i).val =
      if bit then n+(constantMultiplier B rest).gateCount+1+16*(B-1-i.val)+13
      else shiftedWireIndex (n+(constantMultiplier B rest).gateCount)
        (fun j => spliceWireIndex B n wiring ((constantMultiplier B rest).outputs j).val) i :=
  multiplierStep_output_index bit (constantMultiplier B rest) n wiring i

/-- At width zero every digit still contributes its real shared false gate. -/
theorem constantMultiplier_zero_spliceRecords (n : ℕ) (bits : List Bool)
    (wiring : Fin 0 → ℕ) :
    (constantMultiplier 0 bits).chain.spliceRecords n wiring =
      List.replicate (bits.length+1) (⟨0,0,0⟩ : GateRecord) := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    rw [constantMultiplier_spliceRecords_cons,ih]
    cases bit <;> simp [rippleRecordList,List.replicate_add,List.append_assoc]

/-- Exact structural count, retaining false gates even when no adder cell exists. -/
theorem constantMultiplier_gateCount_eq (B : ℕ) (bits : List Bool) :
    (constantMultiplier B bits).gateCount =
      1+bits.length+16*B*(bits.map Bool.toNat).sum := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    rw [constantMultiplier,multiplierStep_gateCount,ih]
    cases bit <;> simp [Nat.mul_add] <;> omega

end BooleanCircuit
namespace GateChain

theorem splice_zeroWord_records {m n B : ℕ} (base : GateChain m n)
    (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.zeroWord B).chain wiring).1.records =
      base.records ++ [⟨0,0,0⟩] := by
  rw [splice_records,BooleanCircuit.zeroWord_spliceRecords]

theorem splice_zeroWord_ramWords {m n B : ℕ} (base : GateChain m n)
    (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.zeroWord B).chain wiring).1.ramWords =
      base.ramWords ++ [0,0,0] := by
  unfold ramWords
  rw [splice_zeroWord_records,List.flatMap_append]
  rfl

theorem splice_zeroWord_output {m n B : ℕ} (base : GateChain m n)
    (wiring : Fin B → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.zeroWord B).chain wiring).2
      ((BooleanCircuit.zeroWord B).outputs i)).val = n := by
  rw [splice_wire_val,BooleanCircuit.zeroWord_output_index]

theorem splice_doubleWithZero_records {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.doubleWithZero c).chain wiring).1.records =
      (base.splice c.chain wiring).1.records ++ [⟨0,0,0⟩] := by
  rw [splice_records,BooleanCircuit.doubleWithZero_spliceRecords,splice_records,List.append_assoc]

theorem splice_doubleWithZero_ramWords {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.doubleWithZero c).chain wiring).1.ramWords =
      (base.splice c.chain wiring).1.ramWords ++ [0,0,0] := by
  unfold ramWords
  rw [splice_doubleWithZero_records,List.flatMap_append]
  rfl

theorem splice_doubleWithZero_output {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.doubleWithZero c).chain wiring).2
      ((BooleanCircuit.doubleWithZero c).outputs i.castSucc)).val =
      shiftedWireIndex (n+c.gateCount)
        (fun j => ((base.splice c.chain wiring).2 (c.outputs j)).val) i := by
  simp_rw [splice_wire_val]
  exact BooleanCircuit.doubleWithZero_output_index c n (fun j => (wiring j).val) i

theorem splice_doubleWithZero_carry {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) :
    ((base.splice (BooleanCircuit.doubleWithZero c).chain wiring).2
      ((BooleanCircuit.doubleWithZero c).outputs (Fin.last B))).val = n+c.gateCount := by
  rw [splice_wire_val,BooleanCircuit.doubleWithZero_carry_index]

theorem splice_multiplierStep_records {m n B : ℕ} (base : GateChain m n)
    (bit : Bool) (c : BooleanCircuit B B) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.multiplierStep bit c).chain wiring).1.records =
      (base.splice c.chain wiring).1.records ++ [⟨0,0,0⟩] ++
        (if bit then rippleRecordList B (n+c.gateCount+1) (fun j => (wiring j).val)
          (shiftedWireIndex (n+c.gateCount)
            (fun j => ((base.splice c.chain wiring).2 (c.outputs j)).val)) (n+c.gateCount) else []) := by
  simp_rw [splice_wire_val]
  rw [splice_records,BooleanCircuit.multiplierStep_spliceRecords,splice_records]
  simp only [List.append_assoc]

theorem splice_multiplierStep_ramWords {m n B : ℕ} (base : GateChain m n)
    (bit : Bool) (c : BooleanCircuit B B) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.multiplierStep bit c).chain wiring).1.ramWords =
      (base.splice c.chain wiring).1.ramWords ++ [0,0,0] ++
        (if bit then (rippleRecordList B (n+c.gateCount+1) (fun j => (wiring j).val)
          (shiftedWireIndex (n+c.gateCount)
            (fun j => ((base.splice c.chain wiring).2 (c.outputs j)).val)) (n+c.gateCount)).flatMap
              GateRecord.words else []) := by
  unfold ramWords
  rw [splice_multiplierStep_records,List.flatMap_append,List.flatMap_append]
  cases bit <;> rfl

theorem splice_multiplierStep_output {m n B : ℕ} (base : GateChain m n)
    (bit : Bool) (c : BooleanCircuit B B) (wiring : Fin B → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.multiplierStep bit c).chain wiring).2
      ((BooleanCircuit.multiplierStep bit c).outputs i)).val =
      if bit then n+c.gateCount+1+16*(B-1-i.val)+13
      else shiftedWireIndex (n+c.gateCount)
        (fun j => ((base.splice c.chain wiring).2 (c.outputs j)).val) i := by
  simp_rw [splice_wire_val]
  exact BooleanCircuit.multiplierStep_output_index bit c n (fun j => (wiring j).val) i

/-- The initial source circuit allocates a false gate even when B=0. -/
theorem splice_constantMultiplier_ramWords_nil {m n B : ℕ} (base : GateChain m n)
    (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.constantMultiplier B []).chain wiring).1.ramWords =
      base.ramWords ++ [0,0,0] := splice_zeroWord_ramWords base wiring

/-- Typed source induction consumes the actual recursive remainder's appended arena and outputs. -/
theorem splice_constantMultiplier_ramWords_cons {m n B : ℕ} (base : GateChain m n)
    (bit : Bool) (rest : List Bool) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.constantMultiplier B (bit::rest)).chain wiring).1.ramWords =
      (base.splice (BooleanCircuit.constantMultiplier B rest).chain wiring).1.ramWords ++ [0,0,0] ++
        (if bit then (rippleRecordList B
          (n+(BooleanCircuit.constantMultiplier B rest).gateCount+1) (fun j => (wiring j).val)
          (shiftedWireIndex (n+(BooleanCircuit.constantMultiplier B rest).gateCount)
            (fun j => ((base.splice (BooleanCircuit.constantMultiplier B rest).chain wiring).2
              ((BooleanCircuit.constantMultiplier B rest).outputs j)).val))
          (n+(BooleanCircuit.constantMultiplier B rest).gateCount)).flatMap GateRecord.words else []) :=
  splice_multiplierStep_ramWords base bit (BooleanCircuit.constantMultiplier B rest) wiring

theorem splice_constantMultiplier_output_cons {m n B : ℕ} (base : GateChain m n)
    (bit : Bool) (rest : List Bool) (wiring : Fin B → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.constantMultiplier B (bit::rest)).chain wiring).2
      ((BooleanCircuit.constantMultiplier B (bit::rest)).outputs i)).val =
      if bit then n+(BooleanCircuit.constantMultiplier B rest).gateCount+1+16*(B-1-i.val)+13
      else shiftedWireIndex (n+(BooleanCircuit.constantMultiplier B rest).gateCount)
        (fun j => ((base.splice (BooleanCircuit.constantMultiplier B rest).chain wiring).2
          ((BooleanCircuit.constantMultiplier B rest).outputs j)).val) i :=
  splice_multiplierStep_output base bit (BooleanCircuit.constantMultiplier B rest) wiring i

end GateChain
end Autoformalization.ReLUQuadrature
