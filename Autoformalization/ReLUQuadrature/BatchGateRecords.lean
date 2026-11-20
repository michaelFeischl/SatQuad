module

public import Autoformalization.ReLUQuadrature.CircuitBatch
public import Autoformalization.ReLUQuadrature.WordGateRecords

/-! Exact forward record order and ports of the existing parallel and finite batch circuits. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace BooleanCircuit

/-- Composition emits the inner circuit before the outer circuit, using its actual ports. -/
theorem compose_spliceRecords {m k l : ℕ} (outer : BooleanCircuit k l)
    (inner : BooleanCircuit m k) (N : ℕ) (wiring : Fin m → ℕ) :
    (outer.compose inner).chain.spliceRecords N wiring = inner.chain.spliceRecords N wiring ++
      outer.chain.spliceRecords (N+inner.gateCount)
        (fun i => spliceWireIndex m N wiring (inner.outputs i).val) :=
  GateChain.splice_spliceRecords inner.chain outer.chain inner.outputs N wiring

theorem compose_output_index {m k l : ℕ} (outer : BooleanCircuit k l)
    (inner : BooleanCircuit m k) (N : ℕ) (wiring : Fin m → ℕ) (i : Fin l) :
    spliceWireIndex m N wiring ((outer.compose inner).outputs i).val =
      spliceWireIndex k (N+inner.gateCount)
        (fun j => spliceWireIndex m N wiring (inner.outputs j).val) (outer.outputs i).val :=
  GateChain.splice_spliceWireIndex inner.chain outer.chain inner.outputs N wiring (outer.outputs i)

/-- A primary-wire projection adds no gate and substitutes its literal input ports. -/
theorem compose_project_spliceRecords {m k l : ℕ} (c : BooleanCircuit k l)
    (ports : Fin k → Fin m) (N : ℕ) (wiring : Fin m → ℕ) :
    (c.compose (project ports)).chain.spliceRecords N wiring =
      c.chain.spliceRecords N (fun i => wiring (ports i)) := by
  rw [compose_spliceRecords]
  simp only [project,gateCount,GateChain.spliceRecords,GateChain.gateCount,List.nil_append,Nat.add_zero,
    spliceWireIndex_primary]

theorem compose_project_output_index {m k l : ℕ} (c : BooleanCircuit k l)
    (ports : Fin k → Fin m) (N : ℕ) (wiring : Fin m → ℕ) (i : Fin l) :
    spliceWireIndex m N wiring ((c.compose (project ports)).outputs i).val =
      spliceWireIndex k N (fun j => wiring (ports j)) (c.outputs i).val := by
  rw [compose_output_index]
  simp only [project,gateCount,GateChain.gateCount,Nat.add_zero,spliceWireIndex_primary]

/-- Parallel composition is physically left first, with shared original primary inputs. -/
theorem parallel_spliceRecords {m k l : ℕ} (left : BooleanCircuit m k)
    (right : BooleanCircuit m l) (N : ℕ) (wiring : Fin m → ℕ) :
    (left.parallel right).chain.spliceRecords N wiring = left.chain.spliceRecords N wiring ++
      right.chain.spliceRecords (N+left.gateCount) wiring := by
  change (left.chain.splice right.chain left.chain.inputWire).1.spliceRecords N wiring = _
  rw [GateChain.splice_spliceRecords]
  simp only [GateChain.inputWire_val,spliceWireIndex_primary,gateCount]

theorem parallel_output_index_left {m k l : ℕ} (left : BooleanCircuit m k)
    (right : BooleanCircuit m l) (N : ℕ) (wiring : Fin m → ℕ) (i : Fin k) :
    spliceWireIndex m N wiring ((left.parallel right).outputs (i.castAdd l)).val =
      spliceWireIndex m N wiring (left.outputs i).val := by
  simp only [parallel,Fin.addCases_left,Fin.val_castAdd]

theorem parallel_output_index_right {m k l : ℕ} (left : BooleanCircuit m k)
    (right : BooleanCircuit m l) (N : ℕ) (wiring : Fin m → ℕ) (i : Fin l) :
    spliceWireIndex m N wiring ((left.parallel right).outputs (i.natAdd k)).val =
      spliceWireIndex m (N+left.gateCount) wiring (right.outputs i).val := by
  simp only [parallel,Fin.addCases_right]
  rw [GateChain.splice_spliceWireIndex]
  simp only [GateChain.inputWire_val,spliceWireIndex_primary,gateCount]

theorem batchCons_spliceRecords {m n B : ℕ} (head : BooleanCircuit m B)
    (tail : BooleanCircuit m (n*B)) (N : ℕ) (wiring : Fin m → ℕ) :
    (batchCons head tail).chain.spliceRecords N wiring = head.chain.spliceRecords N wiring ++
      tail.chain.spliceRecords (N+head.gateCount) wiring := parallel_spliceRecords head tail N wiring

theorem batchCons_output_index_zero {m n B : ℕ} (head : BooleanCircuit m B)
    (tail : BooleanCircuit m (n*B)) (N : ℕ) (wiring : Fin m → ℕ) (j : Fin B) :
    spliceWireIndex m N wiring ((batchCons head tail).outputs (wordWire 0 j)).val =
      spliceWireIndex m N wiring (head.outputs j).val := by
  change spliceWireIndex m N wiring ((head.parallel tail).outputs _).val = _
  simp only [wordWire,Equiv.symm_apply_apply,Fin.cases_zero]
  exact parallel_output_index_left head tail N wiring j

theorem batchCons_output_index_succ {m n B : ℕ} (head : BooleanCircuit m B)
    (tail : BooleanCircuit m (n*B)) (N : ℕ) (wiring : Fin m → ℕ) (i : Fin n) (j : Fin B) :
    spliceWireIndex m N wiring ((batchCons head tail).outputs (wordWire i.succ j)).val =
      spliceWireIndex m (N+head.gateCount) wiring (tail.outputs (wordWire i j)).val := by
  change spliceWireIndex m N wiring ((head.parallel tail).outputs _).val = _
  simp only [wordWire,Equiv.symm_apply_apply,Fin.cases_succ]
  exact parallel_output_index_right head tail N wiring (wordWire i j)

/-- Only an empty family is gate-free; zero output width does not erase its members' gates. -/
theorem batch_nil_spliceRecords (m B N : ℕ) (circuits : Fin 0 → BooleanCircuit m B)
    (wiring : Fin m → ℕ) : (batch m B 0 circuits).chain.spliceRecords N wiring = [] := rfl

theorem batch_cons_spliceRecords (m B n N : ℕ) (circuits : Fin (n+1) → BooleanCircuit m B)
    (wiring : Fin m → ℕ) :
    (batch m B (n+1) circuits).chain.spliceRecords N wiring =
      (circuits 0).chain.spliceRecords N wiring ++
      (batch m B n (fun i => circuits i.succ)).chain.spliceRecords (N+(circuits 0).gateCount) wiring :=
  batchCons_spliceRecords _ _ N wiring

theorem batch_output_index_zero (m B n N : ℕ) (circuits : Fin (n+1) → BooleanCircuit m B)
    (wiring : Fin m → ℕ) (j : Fin B) :
    spliceWireIndex m N wiring ((batch m B (n+1) circuits).outputs (wordWire 0 j)).val =
      spliceWireIndex m N wiring ((circuits 0).outputs j).val := batchCons_output_index_zero _ _ N wiring j

theorem batch_output_index_succ (m B n N : ℕ) (circuits : Fin (n+1) → BooleanCircuit m B)
    (wiring : Fin m → ℕ) (i : Fin n) (j : Fin B) :
    spliceWireIndex m N wiring ((batch m B (n+1) circuits).outputs (wordWire i.succ j)).val =
      spliceWireIndex m (N+(circuits 0).gateCount) wiring
        ((batch m B n (fun a => circuits a.succ)).outputs (wordWire i j)).val :=
  batchCons_output_index_succ _ _ N wiring i j

/-- Number of actual gates emitted by the strictly earlier members of a batch. -/
@[expose] def batchGatePrefix {m B : ℕ} : {n : ℕ} → (Fin n → BooleanCircuit m B) → Fin n → ℕ
  | 0,_,i => i.elim0
  | _+1,circuits,i => Fin.cases 0 (fun j => (circuits 0).gateCount+
      batchGatePrefix (fun a => circuits a.succ) j) i

/-- Every block keeps its own literal output map at the accumulated earlier gate offset. -/
theorem batch_output_index (m B n N : ℕ) (circuits : Fin n → BooleanCircuit m B)
    (wiring : Fin m → ℕ) (i : Fin n) (j : Fin B) :
    spliceWireIndex m N wiring ((batch m B n circuits).outputs (wordWire i j)).val =
      spliceWireIndex m (N+batchGatePrefix circuits i) wiring ((circuits i).outputs j).val := by
  induction n generalizing N with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa only [batchGatePrefix,Fin.cases_zero,Nat.add_zero] using
        batch_output_index_zero m B n N circuits wiring j
    · rw [batch_output_index_succ,ih]
      simp only [batchGatePrefix,Fin.cases_succ,Nat.add_assoc]

/-- The complete record list is the original family order, with the true prefix gate counts. -/
theorem batch_spliceRecords (m B n N : ℕ) (circuits : Fin n → BooleanCircuit m B)
    (wiring : Fin m → ℕ) :
    (batch m B n circuits).chain.spliceRecords N wiring =
      (List.ofFn (fun i => (circuits i).chain.spliceRecords
        (N+batchGatePrefix circuits i) wiring)).flatten := by
  induction n generalizing N with
  | zero => simp only [batch_nil_spliceRecords,List.ofFn_zero,List.flatten_nil]
  | succ n ih =>
    rw [batch_cons_spliceRecords,ih,List.ofFn_succ,List.flatten_cons]
    simp only [batchGatePrefix,Fin.cases_zero,Fin.cases_succ,Nat.add_zero,Nat.add_assoc]

end BooleanCircuit
namespace GateChain

/-- Typed composition retains the complete actual inner splice and then appends the outer records. -/
theorem splice_compose_ramWords {m N k l q : ℕ} (base : GateChain m N)
    (outer : BooleanCircuit l q) (inner : BooleanCircuit k l) (wiring : Fin k → Fin N) :
    (base.splice (outer.compose inner).chain wiring).1.ramWords =
      (base.splice inner.chain wiring).1.ramWords ++
      (outer.chain.spliceRecords (N+inner.gateCount)
        (fun j => ((base.splice inner.chain wiring).2 (inner.outputs j)).val)).flatMap GateRecord.words := by
  unfold ramWords
  simp_rw [splice_records,BooleanCircuit.compose_spliceRecords,splice_wire_val]
  simp only [List.flatMap_append,List.append_assoc]

theorem splice_compose_output {m N k l q : ℕ} (base : GateChain m N)
    (outer : BooleanCircuit l q) (inner : BooleanCircuit k l) (wiring : Fin k → Fin N) (i : Fin q) :
    ((base.splice (outer.compose inner).chain wiring).2 ((outer.compose inner).outputs i)).val =
      (((base.splice inner.chain wiring).1.splice outer.chain
        (fun j => (base.splice inner.chain wiring).2 (inner.outputs j))).2 (outer.outputs i)).val := by
  simp_rw [splice_wire_val]
  exact BooleanCircuit.compose_output_index outer inner N _ i

theorem splice_parallel_ramWords {m N k l q : ℕ} (base : GateChain m N)
    (left : BooleanCircuit k l) (right : BooleanCircuit k q) (wiring : Fin k → Fin N) :
    (base.splice (left.parallel right).chain wiring).1.ramWords =
      (base.splice left.chain wiring).1.ramWords ++
      (right.chain.spliceRecords (N+left.gateCount) (fun j => (wiring j).val)).flatMap GateRecord.words := by
  unfold ramWords
  rw [splice_records,BooleanCircuit.parallel_spliceRecords,splice_records]
  simp only [List.flatMap_append,List.append_assoc]

theorem splice_batch_nil_ramWords {m N k B : ℕ} (base : GateChain m N)
    (circuits : Fin 0 → BooleanCircuit k B) (wiring : Fin k → Fin N) :
    (base.splice (BooleanCircuit.batch k B 0 circuits).chain wiring).1.ramWords = base.ramWords := rfl

theorem splice_batch_cons_ramWords {m N k B n : ℕ} (base : GateChain m N)
    (circuits : Fin (n+1) → BooleanCircuit k B) (wiring : Fin k → Fin N) :
    (base.splice (BooleanCircuit.batch k B (n+1) circuits).chain wiring).1.ramWords =
      (base.splice (circuits 0).chain wiring).1.ramWords ++
      ((BooleanCircuit.batch k B n (fun i => circuits i.succ)).chain.spliceRecords
        (N+(circuits 0).gateCount) (fun j => (wiring j).val)).flatMap GateRecord.words :=
  splice_parallel_ramWords base (circuits 0) (BooleanCircuit.batch k B n (fun i => circuits i.succ)) wiring

theorem splice_batch_output_zero {m N k B n : ℕ} (base : GateChain m N)
    (circuits : Fin (n+1) → BooleanCircuit k B) (wiring : Fin k → Fin N) (j : Fin B) :
    ((base.splice (BooleanCircuit.batch k B (n+1) circuits).chain wiring).2
      ((BooleanCircuit.batch k B (n+1) circuits).outputs (BooleanCircuit.wordWire 0 j))).val =
      ((base.splice (circuits 0).chain wiring).2 ((circuits 0).outputs j)).val := by
  simp_rw [splice_wire_val]
  exact BooleanCircuit.batch_output_index_zero k B n N circuits _ j

theorem splice_batch_output_succ {m N k B n : ℕ} (base : GateChain m N)
    (circuits : Fin (n+1) → BooleanCircuit k B) (wiring : Fin k → Fin N) (i : Fin n) (j : Fin B) :
    ((base.splice (BooleanCircuit.batch k B (n+1) circuits).chain wiring).2
      ((BooleanCircuit.batch k B (n+1) circuits).outputs (BooleanCircuit.wordWire i.succ j))).val =
      (((base.splice (circuits 0).chain wiring).1.splice
        (BooleanCircuit.batch k B n (fun a => circuits a.succ)).chain
        (fun a => (wiring a).castAdd (circuits 0).chain.gateCount)).2
        ((BooleanCircuit.batch k B n (fun a => circuits a.succ)).outputs (BooleanCircuit.wordWire i j))).val := by
  simp_rw [splice_wire_val,Fin.val_castAdd]
  exact BooleanCircuit.batch_output_index_succ k B n N circuits _ i j

/-- Complete arbitrary-base RAM sequence, in original finite-family order. -/
theorem splice_batch_ramWords {m N k B n : ℕ} (base : GateChain m N)
    (circuits : Fin n → BooleanCircuit k B) (wiring : Fin k → Fin N) :
    (base.splice (BooleanCircuit.batch k B n circuits).chain wiring).1.ramWords = base.ramWords ++
      ((List.ofFn (fun i => (circuits i).chain.spliceRecords
        (N+BooleanCircuit.batchGatePrefix circuits i) (fun j => (wiring j).val))).flatten).flatMap
          GateRecord.words := by
  unfold ramWords
  rw [splice_records,BooleanCircuit.batch_spliceRecords,List.flatMap_append]

theorem splice_batch_output {m N k B n : ℕ} (base : GateChain m N)
    (circuits : Fin n → BooleanCircuit k B) (wiring : Fin k → Fin N) (i : Fin n) (j : Fin B) :
    ((base.splice (BooleanCircuit.batch k B n circuits).chain wiring).2
      ((BooleanCircuit.batch k B n circuits).outputs (BooleanCircuit.wordWire i j))).val =
      spliceWireIndex k (N+BooleanCircuit.batchGatePrefix circuits i)
        (fun a => (wiring a).val) ((circuits i).outputs j).val := by
  rw [splice_wire_val,BooleanCircuit.batch_output_index]

end GateChain
end Autoformalization.ReLUQuadrature
