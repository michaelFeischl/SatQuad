module

public import Autoformalization.ReLUQuadrature.WordGates
public import Autoformalization.ReLUQuadrature.SpliceAssociativity
import Mathlib.Data.List.OfFn

/-! Literal physical records and output references for the existing parallel word gates. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem spliceWireIndex_primary {m : ℕ} (n : ℕ) (wiring : Fin m → ℕ) (i : Fin m) :
    spliceWireIndex m n wiring i.val = wiring i := by
  simp only [spliceWireIndex, i.isLt, ↓reduceDIte]

/-- A gate referring only to primary wires is independent of the offset for new auxiliary wires. -/
theorem Gate.spliceRecord_primary {m : ℕ} (g : Gate m) (n N : ℕ) (wiring : Fin m → ℕ) :
    g.spliceRecord n wiring = g.spliceRecord N wiring := by
  cases g with
  | fixed b => rfl
  | not a => simp [Gate.spliceRecord, spliceWireIndex, a.isLt]
  | and a b => simp [Gate.spliceRecord, spliceWireIndex, a.isLt, b.isLt]

namespace BooleanCircuit

/-- Appending a parallel primary-input gate adds exactly its literal relabeled record. -/
theorem parallel_ofGate_spliceRecords {m q : ℕ} (c : BooleanCircuit m q) (g : Gate m)
    (n : ℕ) (wiring : Fin m → ℕ) :
    (c.parallel (ofGate g)).chain.spliceRecords n wiring = c.chain.spliceRecords n wiring ++ [g.spliceRecord n wiring] := by
  change (c.chain.splice (ofGate g).chain c.chain.inputWire).1.spliceRecords n wiring = _
  rw [GateChain.splice_spliceRecords]
  have hw : (fun j => spliceWireIndex m n wiring (c.chain.inputWire j).val) = wiring := by
    funext j
    simp [GateChain.inputWire_val, spliceWireIndex, j.isLt]
  rw [hw]
  simp only [ofGate, GateChain.spliceRecords, List.nil_append]
  rw [Gate.spliceRecord_primary g (n + c.chain.gateCount) n wiring]

/-- Literal record order is the original finite-family order, with no extra wiring gates. -/
theorem parallelGates_spliceRecords {m q : ℕ} (gates : Fin q → Gate m) (n : ℕ) (wiring : Fin m → ℕ) :
    (parallelGates q gates).chain.spliceRecords n wiring = List.ofFn (fun i => (gates i).spliceRecord n wiring) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [parallelGates, parallel_ofGate_spliceRecords, ih, List.ofFn_succ']
    simp only [List.concat_eq_append]

/-- The i-th parallel gate creates exactly the global output wire n+i. -/
theorem parallelGates_output_index {m q : ℕ} (gates : Fin q → Gate m) (n : ℕ)
    (wiring : Fin m → ℕ) (i : Fin q) :
    spliceWireIndex m n wiring ((parallelGates q gates).outputs i).val = n + i.val := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change spliceWireIndex m n wiring
        (((parallelGates q (fun j => gates j.castSucc)).parallel (ofGate (gates (Fin.last q)))).outputs
          ((0 : Fin 1).natAdd q)).val = n + q
      simp only [parallel, Fin.addCases_right]
      rw [GateChain.splice_spliceWireIndex]
      have hc : (parallelGates q (fun j => gates j.castSucc)).chain.gateCount = q := parallelGates_gateCount _
      simp [ofGate, spliceWireIndex, hc]
    · change spliceWireIndex m n wiring
        (((parallelGates q (fun j => gates j.castSucc)).parallel (ofGate (gates (Fin.last q)))).outputs
          (j.castAdd 1)).val = n + j.val
      simp only [parallel, Fin.addCases_left, Fin.val_castAdd]
      exact ih _ j

theorem bitwiseNot_spliceRecords (B n : ℕ) (wiring : Fin B → ℕ) :
    (bitwiseNot B).chain.spliceRecords n wiring = List.ofFn (fun i => (⟨1, wiring i, 0⟩ : GateRecord)) := by
  rw [bitwiseNot, parallelGates_spliceRecords]
  congr 1
  funext i
  simp [Gate.spliceRecord, spliceWireIndex, i.isLt]

theorem bitwiseAnd_spliceRecords (B n : ℕ) (wiring : Fin (B + B) → ℕ) :
    (bitwiseAnd B).chain.spliceRecords n wiring = List.ofFn
      (fun i : Fin B => (⟨2, wiring (i.castAdd B), wiring (i.natAdd B)⟩ : GateRecord)) := by
  rw [bitwiseAnd, parallelGates_spliceRecords]
  congr 1
  funext i
  simp only [Gate.spliceRecord, spliceWireIndex_primary]

theorem bitwiseNot_output_index (B n : ℕ) (wiring : Fin B → ℕ) (i : Fin B) :
    spliceWireIndex B n wiring ((bitwiseNot B).outputs i).val = n + i.val :=
  parallelGates_output_index _ n wiring i

theorem bitwiseAnd_output_index (B n : ℕ) (wiring : Fin (B + B) → ℕ) (i : Fin B) :
    spliceWireIndex (B + B) n wiring ((bitwiseAnd B).outputs i).val = n + i.val :=
  parallelGates_output_index _ n wiring i

/-- The sign-complement NOT is emitted first, followed by one AND per source bit in MSB order. -/
theorem reluMask_succ_spliceRecords (k n : ℕ) (wiring : Fin (k + 1) → ℕ) :
    (reluMask (k + 1)).chain.spliceRecords n wiring =
      [⟨1, wiring 0, 0⟩] ++ List.ofFn (fun i : Fin (k + 1) => (⟨2, wiring i, n⟩ : GateRecord)) := by
  change ((signStage k).chain.splice
    (parallelGates (k + 1) (fun i => Gate.and i.castSucc (Fin.last (k + 1)))).chain
    (signStage k).outputs).1.spliceRecords n wiring = _
  rw [GateChain.splice_spliceRecords, parallelGates_spliceRecords]
  simp only [signStage, GateChain.spliceRecords, GateChain.gateCount, Gate.spliceRecord,
    List.nil_append, Nat.zero_add]
  have hn (i : Fin (k + 1)) : spliceWireIndex (k + 1) n wiring i.val = wiring i := by
    simp [spliceWireIndex, i.isLt]
  simp only [hn]
  congr 2
  funext i
  simp [spliceWireIndex, i.isLt]

/-- The first new wire is the complemented sign; the bit outputs follow it in source order. -/
theorem reluMask_succ_output_index (k n : ℕ) (wiring : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    spliceWireIndex (k + 1) n wiring ((reluMask (k + 1)).outputs i).val = n + 1 + i.val := by
  change spliceWireIndex (k + 1) n wiring (((signStage k).chain.splice
    (parallelGates (k + 1) (fun j => Gate.and j.castSucc (Fin.last (k + 1)))).chain
    (signStage k).outputs).2 ((parallelGates (k + 1) (fun j => Gate.and j.castSucc (Fin.last (k + 1)))).outputs i)).val = _
  rw [GateChain.splice_spliceWireIndex, parallelGates_output_index]
  rfl

end BooleanCircuit
/-- Primary input records coincide with literal finite relabeling of the original gate. -/
theorem Gate.spliceRecord_eq_relabel {m n : ℕ} (g : Gate m) (wiring : Fin m → Fin n) :
    g.spliceRecord n (fun i => (wiring i).val) = (g.relabel wiring).toRecord := by
  cases g <;> simp only [Gate.spliceRecord, spliceWireIndex_primary, Gate.relabel, Gate.toRecord]

namespace GateChain

/-- The actual parallel splice retains every original base record, followed by the ordered relabeled gates. -/
theorem splice_parallelGates_records {m n k q : ℕ} (base : GateChain m n) (gates : Fin q → Gate k)
    (wiring : Fin k → Fin n) :
    (base.splice (BooleanCircuit.parallelGates q gates).chain wiring).1.records =
      base.records ++ List.ofFn (fun i => ((gates i).relabel wiring).toRecord) := by
  rw [splice_records, BooleanCircuit.parallelGates_spliceRecords]
  simp only [Gate.spliceRecord_eq_relabel]

theorem splice_parallelGates_ramWords {m n k q : ℕ} (base : GateChain m n) (gates : Fin q → Gate k)
    (wiring : Fin k → Fin n) :
    (base.splice (BooleanCircuit.parallelGates q gates).chain wiring).1.ramWords =
      base.ramWords ++ (List.ofFn (fun i => ((gates i).relabel wiring).toRecord)).flatMap GateRecord.words := by
  unfold ramWords
  rw [splice_parallelGates_records, List.flatMap_append]

theorem splice_parallelGates_output {m n k q : ℕ} (base : GateChain m n) (gates : Fin q → Gate k)
    (wiring : Fin k → Fin n) (i : Fin q) :
    ((base.splice (BooleanCircuit.parallelGates q gates).chain wiring).2
      ((BooleanCircuit.parallelGates q gates).outputs i)).val = n + i.val := by
  rw [splice_wire_val, BooleanCircuit.parallelGates_output_index]

theorem splice_bitwiseNot_records {m n : ℕ} (base : GateChain m n) (B : ℕ) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.bitwiseNot B).chain wiring).1.records =
      base.records ++ List.ofFn (fun i => (⟨1, (wiring i).val, 0⟩ : GateRecord)) := by
  rw [splice_records, BooleanCircuit.bitwiseNot_spliceRecords]

theorem splice_bitwiseNot_ramWords {m n : ℕ} (base : GateChain m n) (B : ℕ) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.bitwiseNot B).chain wiring).1.ramWords =
      base.ramWords ++ (List.ofFn (fun i => (⟨1, (wiring i).val, 0⟩ : GateRecord))).flatMap GateRecord.words := by
  unfold ramWords
  rw [splice_bitwiseNot_records, List.flatMap_append]

theorem splice_bitwiseNot_output {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin B → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.bitwiseNot B).chain wiring).2 ((BooleanCircuit.bitwiseNot B).outputs i)).val = n + i.val := by
  rw [splice_wire_val, BooleanCircuit.bitwiseNot_output_index]

theorem splice_bitwiseAnd_records {m n : ℕ} (base : GateChain m n) (B : ℕ) (wiring : Fin (B + B) → Fin n) :
    (base.splice (BooleanCircuit.bitwiseAnd B).chain wiring).1.records = base.records ++ List.ofFn
      (fun i : Fin B => (⟨2, (wiring (i.castAdd B)).val, (wiring (i.natAdd B)).val⟩ : GateRecord)) := by
  rw [splice_records, BooleanCircuit.bitwiseAnd_spliceRecords]

theorem splice_bitwiseAnd_ramWords {m n : ℕ} (base : GateChain m n) (B : ℕ) (wiring : Fin (B + B) → Fin n) :
    (base.splice (BooleanCircuit.bitwiseAnd B).chain wiring).1.ramWords = base.ramWords ++
      (List.ofFn (fun i : Fin B => (⟨2, (wiring (i.castAdd B)).val, (wiring (i.natAdd B)).val⟩ : GateRecord))).flatMap GateRecord.words := by
  unfold ramWords
  rw [splice_bitwiseAnd_records, List.flatMap_append]

theorem splice_bitwiseAnd_output {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin (B + B) → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.bitwiseAnd B).chain wiring).2 ((BooleanCircuit.bitwiseAnd B).outputs i)).val = n + i.val := by
  rw [splice_wire_val, BooleanCircuit.bitwiseAnd_output_index]

/-- Zero-width ReLU is the actual empty projection and contributes no record. -/
theorem splice_reluMask_zero_records {m n : ℕ} (base : GateChain m n) (wiring : Fin 0 → Fin n) :
    (base.splice (BooleanCircuit.reluMask 0).chain wiring).1.records = base.records := rfl

theorem splice_reluMask_zero_ramWords {m n : ℕ} (base : GateChain m n) (wiring : Fin 0 → Fin n) :
    (base.splice (BooleanCircuit.reluMask 0).chain wiring).1.ramWords = base.ramWords := rfl

/-- Sign NOT is the first physical gate; every subsequent AND uses its actual new wire n. -/
theorem splice_reluMask_succ_records {m n : ℕ} (base : GateChain m n) (k : ℕ) (wiring : Fin (k + 1) → Fin n) :
    (base.splice (BooleanCircuit.reluMask (k + 1)).chain wiring).1.records = base.records ++
      ([(⟨1, (wiring 0).val, 0⟩ : GateRecord)] ++ List.ofFn (fun i : Fin (k + 1) => (⟨2, (wiring i).val, n⟩ : GateRecord))) := by
  rw [splice_records, BooleanCircuit.reluMask_succ_spliceRecords]

theorem splice_reluMask_succ_ramWords {m n : ℕ} (base : GateChain m n) (k : ℕ) (wiring : Fin (k + 1) → Fin n) :
    (base.splice (BooleanCircuit.reluMask (k + 1)).chain wiring).1.ramWords = base.ramWords ++
      ([(⟨1, (wiring 0).val, 0⟩ : GateRecord)] ++ List.ofFn (fun i : Fin (k + 1) => (⟨2, (wiring i).val, n⟩ : GateRecord))).flatMap GateRecord.words := by
  unfold ramWords
  rw [splice_reluMask_succ_records, List.flatMap_append]

theorem splice_reluMask_succ_output {m n : ℕ} (base : GateChain m n) (k : ℕ)
    (wiring : Fin (k + 1) → Fin n) (i : Fin (k + 1)) :
    ((base.splice (BooleanCircuit.reluMask (k + 1)).chain wiring).2
      ((BooleanCircuit.reluMask (k + 1)).outputs i)).val = n + 1 + i.val := by
  rw [splice_wire_val, BooleanCircuit.reluMask_succ_output_index]

end GateChain
end Autoformalization.ReLUQuadrature
