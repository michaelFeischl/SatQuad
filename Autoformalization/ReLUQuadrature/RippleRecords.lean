module

public import Autoformalization.ReLUQuadrature.SpliceAssociativity
public import Autoformalization.ReLUQuadrature.RippleAdder
import Mathlib.Data.List.OfFn

/-! Exact low-to-high physical gate records and outputs of the existing MSB-first ripple adder. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The final carry is the original input for width zero and the last full-adder carry otherwise. -/
def rippleCarryIndex (B n carry : ℕ) : ℕ :=
  if B = 0 then carry else n + 16 * (B - 1) + 15

@[simp] theorem rippleCarryIndex_zero (n carry : ℕ) : rippleCarryIndex 0 n carry = carry := rfl

@[simp] theorem rippleCarryIndex_succ (i n carry : ℕ) : rippleCarryIndex (i + 1) n carry = n + 16 * i + 15 := by
  simp [rippleCarryIndex]

/-- Literal low-word recursion, followed by the MSB cell, in physical gate append order. -/
def rippleRecordList : (B : ℕ) → ℕ → (Fin B → ℕ) → (Fin B → ℕ) → ℕ → List GateRecord
  | 0, _, _, _, _ => []
  | B + 1, n, left, right, carry =>
      rippleRecordList B n (fun i => left i.succ) (fun i => right i.succ) carry ++
        BooleanCircuit.fullAdder.chain.spliceRecords (n + 16 * B)
          ![left 0, right 0, rippleCarryIndex B n carry]

namespace BooleanCircuit

theorem rippleLower_chain_gateCount {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1)) :
    (rippleLower c).chain.gateCount = c.chain.gateCount := by
  change (rippleLower c).gateCount = c.gateCount
  rw [rippleLower, compose_gateCount, project_gateCount, Nat.zero_add]

theorem rippleLower_spliceRecords {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (n : ℕ) (wiring : Fin ((B + 1) + (B + 1) + 1) → ℕ) :
    (rippleLower c).chain.spliceRecords n wiring =
      c.chain.spliceRecords n (fun i => wiring (rippleTailWiring B i)) := by
  change (GateChain.inputs.splice c.chain (rippleTailWiring B)).1.spliceRecords n wiring = _
  rw [GateChain.splice_spliceRecords]
  simp only [GateChain.spliceRecords, GateChain.gateCount, Nat.add_zero, List.nil_append]
  congr 1
  funext i
  simp [spliceWireIndex, (rippleTailWiring B i).isLt]

theorem rippleLower_output_index {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (n : ℕ) (wiring : Fin ((B + 1) + (B + 1) + 1) → ℕ) (i : Fin (B + 1)) :
    spliceWireIndex ((B + 1) + (B + 1) + 1) n wiring ((rippleLower c).outputs i).val =
      spliceWireIndex (B + B + 1) n (fun j => wiring (rippleTailWiring B j)) (c.outputs i).val := by
  change spliceWireIndex _ n wiring ((GateChain.inputs.splice c.chain (rippleTailWiring B)).2 (c.outputs i)).val = _
  rw [GateChain.splice_wire_val, spliceWireIndex_comp _ n (Nat.le_refl _)]
  simp only [Nat.sub_self, Nat.add_zero]
  congr 1
  funext j
  simp [spliceWireIndex, (rippleTailWiring B j).isLt]

theorem rippleCellWiring_index {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (n : ℕ) (wiring : Fin ((B + 1) + (B + 1) + 1) → ℕ) :
    (fun i => spliceWireIndex ((B + 1) + (B + 1) + 1) n wiring (rippleCellWiring c i).val) =
      ![wiring (rippleLeftWire (B + 1) 0), wiring (rippleRightWire (B + 1) 0),
        spliceWireIndex (B + B + 1) n (fun j => wiring (rippleTailWiring B j)) (c.outputs (Fin.last B)).val] := by
  funext i
  fin_cases i
  · simp [rippleCellWiring, GateChain.inputWire_val, spliceWireIndex, (rippleLeftWire (B + 1) 0).isLt]
  · simp [rippleCellWiring, GateChain.inputWire_val, spliceWireIndex, (rippleRightWire (B + 1) 0).isLt]
  · simpa [rippleCellWiring] using rippleLower_output_index c n wiring (Fin.last B)

theorem rippleStep_spliceRecords {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (n : ℕ) (wiring : Fin ((B + 1) + (B + 1) + 1) → ℕ) :
    (rippleStep c).chain.spliceRecords n wiring =
      c.chain.spliceRecords n (fun i => wiring (rippleTailWiring B i)) ++
        fullAdder.chain.spliceRecords (n + c.chain.gateCount)
          ![wiring (rippleLeftWire (B + 1) 0), wiring (rippleRightWire (B + 1) 0),
            spliceWireIndex (B + B + 1) n (fun j => wiring (rippleTailWiring B j)) (c.outputs (Fin.last B)).val] := by
  change ((rippleLower c).chain.splice fullAdder.chain (rippleCellWiring c)).1.spliceRecords n wiring = _
  rw [GateChain.splice_spliceRecords, rippleLower_spliceRecords, rippleLower_chain_gateCount, rippleCellWiring_index]

theorem rippleStep_sum_zero_index {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (n : ℕ) (wiring : Fin ((B + 1) + (B + 1) + 1) → ℕ) :
    spliceWireIndex ((B + 1) + (B + 1) + 1) n wiring ((rippleStep c).outputs (0 : Fin (B + 1)).castSucc).val =
      n + c.chain.gateCount + 13 := by
  simp only [rippleStep, Fin.lastCases_castSucc, Fin.cases_zero]
  rw [GateChain.splice_spliceWireIndex, rippleLower_chain_gateCount]
  simp [fullAdder, spliceWireIndex]

theorem rippleStep_carry_index {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (n : ℕ) (wiring : Fin ((B + 1) + (B + 1) + 1) → ℕ) :
    spliceWireIndex ((B + 1) + (B + 1) + 1) n wiring ((rippleStep c).outputs (Fin.last (B + 1))).val =
      n + c.chain.gateCount + 15 := by
  simp only [rippleStep, Fin.lastCases_last]
  rw [GateChain.splice_spliceWireIndex, rippleLower_chain_gateCount]
  simp [fullAdder, spliceWireIndex]

theorem rippleStep_sum_succ_index {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (n : ℕ) (wiring : Fin ((B + 1) + (B + 1) + 1) → ℕ) (i : Fin B) :
    spliceWireIndex ((B + 1) + (B + 1) + 1) n wiring ((rippleStep c).outputs i.succ.castSucc).val =
      spliceWireIndex (B + B + 1) n (fun j => wiring (rippleTailWiring B j)) (c.outputs i.castSucc).val := by
  simp only [rippleStep, Fin.lastCases_castSucc, Fin.cases_succ, Fin.val_castAdd]
  exact rippleLower_output_index c n wiring i.castSucc

/-- The zero-width source circuit forwards the actual carry; positive widths expose the last cell carry. -/
theorem rippleAdder_carry_index (B n : ℕ) (wiring : Fin (B + B + 1) → ℕ) :
    spliceWireIndex (B + B + 1) n wiring ((rippleAdder B).outputs (Fin.last B)).val =
      rippleCarryIndex B n (wiring (Fin.last (B + B))) := by
  cases B with
  | zero => simp [rippleAdder, project, spliceWireIndex, rippleCarryIndex]
  | succ B =>
    rw [rippleAdder, rippleStep_carry_index]
    change n + (rippleAdder B).gateCount + 15 = _
    rw [rippleAdder_gateCount]
    simp [rippleCarryIndex]

/-- MSB-first sum positions refer to the cells generated in the opposite, low-to-high order. -/
theorem rippleAdder_sum_index (B n : ℕ) (wiring : Fin (B + B + 1) → ℕ) (i : Fin B) :
    spliceWireIndex (B + B + 1) n wiring ((rippleAdder B).outputs i.castSucc).val =
      n + 16 * (B - 1 - i.val) + 13 := by
  induction B with
  | zero => exact Fin.elim0 i
  | succ B ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [rippleAdder, rippleStep_sum_zero_index]
      change n + (rippleAdder B).gateCount + 13 = _
      rw [rippleAdder_gateCount]
      simp
    · rw [rippleAdder, rippleStep_sum_succ_index, ih]
      simp only [Fin.val_succ]
      congr 2
      omega

/-- Literal records are emitted from the least significant cell up to the most significant cell. -/
theorem rippleAdder_spliceRecords (B n : ℕ) (wiring : Fin (B + B + 1) → ℕ) :
    (rippleAdder B).chain.spliceRecords n wiring =
      rippleRecordList B n (fun i => wiring (rippleLeftWire B i))
        (fun i => wiring (rippleRightWire B i)) (wiring (Fin.last (B + B))) := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [rippleAdder, rippleStep_spliceRecords, ih, rippleAdder_carry_index]
    have hg : (rippleAdder B).chain.gateCount = 16 * B := rippleAdder_gateCount B
    simp only [hg, rippleRecordList, rippleTailWiring_left, rippleTailWiring_right, rippleTailWiring_carry]

/-- The sum produced by iteration i occupies the actual global wire n+16*i+13. -/
theorem rippleAdder_low_sum_index (B n : ℕ) (wiring : Fin (B + B + 1) → ℕ) (i : Fin B) :
    spliceWireIndex (B + B + 1) n wiring ((rippleAdder B).outputs i.rev.castSucc).val =
      n + 16 * i.val + 13 := by
  rw [rippleAdder_sum_index]
  have hi := i.isLt
  simp only [Fin.val_rev]
  congr 2
  omega

end BooleanCircuit

/-- Exactly sixteen source gates are generated per full-adder cell. -/
theorem rippleRecordList_length (B n : ℕ) (left right : Fin B → ℕ) (carry : ℕ) :
    (rippleRecordList B n left right carry).length = 16 * B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [rippleRecordList, List.length_append, ih, GateChain.spliceRecords_length]
    change 16 * B + 16 = 16 * (B + 1)
    omega

/-- Equivalent iteration-indexed blocks: iteration zero consumes the LSBs and the incoming carry. -/
theorem rippleRecordList_ofFn (B n : ℕ) (left right : Fin B → ℕ) (carry : ℕ) :
    rippleRecordList B n left right carry =
      (List.ofFn (fun i : Fin B => BooleanCircuit.fullAdder.chain.spliceRecords (n + 16 * i.val)
        ![left i.rev, right i.rev, rippleCarryIndex i.val n carry])).flatten := by
  induction B with
  | zero => simp [rippleRecordList]
  | succ B ih =>
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, Fin.rev_castSucc, Fin.rev_last, Fin.val_castSucc, Fin.val_last]
    rw [rippleRecordList, ih]

/-- Each cell contributes exactly three RAM words per gate. -/
theorem rippleRecordList_words_length (B n : ℕ) (left right : Fin B → ℕ) (carry : ℕ) :
    ((rippleRecordList B n left right carry).flatMap GateRecord.words).length = 48 * B := by
  have hlen (records : List GateRecord) : (records.flatMap GateRecord.words).length = 3 * records.length := by
    induction records with
    | nil => rfl
    | cons r rs ih => simp [List.flatMap_cons, ih, GateRecord.words_length]; omega
  rw [hlen, rippleRecordList_length]
  omega

/-- The complete actual spliced RAM list retains the prior base and appends precisely the low-first records. -/
theorem GateChain.splice_rippleAdder_ramWords {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B + B + 1) → Fin n) :
    (base.splice (BooleanCircuit.rippleAdder B).chain wiring).1.ramWords =
      base.ramWords ++ (rippleRecordList B n
        (fun i => (wiring (BooleanCircuit.rippleLeftWire B i)).val)
        (fun i => (wiring (BooleanCircuit.rippleRightWire B i)).val)
        (wiring (Fin.last (B + B))).val).flatMap GateRecord.words := by
  unfold ramWords
  rw [splice_records, List.flatMap_append, BooleanCircuit.rippleAdder_spliceRecords]

/-- Iteration-indexed physical RAM blocks of the actual source circuit, with the old base retained. -/
theorem GateChain.splice_rippleAdder_ramWords_low_first {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B + B + 1) → Fin n) :
    (base.splice (BooleanCircuit.rippleAdder B).chain wiring).1.ramWords =
      base.ramWords ++ ((List.ofFn (fun i : Fin B =>
        BooleanCircuit.fullAdder.chain.spliceRecords (n + 16 * i.val)
          ![(wiring (BooleanCircuit.rippleLeftWire B i.rev)).val,
            (wiring (BooleanCircuit.rippleRightWire B i.rev)).val,
            rippleCarryIndex i.val n (wiring (Fin.last (B + B))).val])).flatten).flatMap GateRecord.words := by
  rw [splice_rippleAdder_ramWords, rippleRecordList_ofFn]

/-- Actual dependent output references agree with the physical low-first iteration positions. -/
theorem GateChain.splice_rippleAdder_sum {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B + B + 1) → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.rippleAdder B).chain wiring).2
      ((BooleanCircuit.rippleAdder B).outputs i.rev.castSucc)).val = n + 16 * i.val + 13 := by
  rw [splice_wire_val, BooleanCircuit.rippleAdder_low_sum_index]

theorem GateChain.splice_rippleAdder_carry {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B + B + 1) → Fin n) :
    ((base.splice (BooleanCircuit.rippleAdder B).chain wiring).2
      ((BooleanCircuit.rippleAdder B).outputs (Fin.last B))).val =
      rippleCarryIndex B n (wiring (Fin.last (B + B))).val := by
  rw [splice_wire_val, BooleanCircuit.rippleAdder_carry_index]

end Autoformalization.ReLUQuadrature
