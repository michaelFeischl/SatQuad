module

public import Autoformalization.ReLUQuadrature.GateRecords
public import Autoformalization.ReLUQuadrature.CircuitComposition

/-! Direct numeric wire substitution for append-only generation of fixed circuit templates. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Input references use the supplied map; later wires use the global append offset. -/
def spliceWireIndex (k n : ℕ) (wiring : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h : i < k then wiring ⟨i,h⟩ else n+(i-k)

/-- The actual dependent splice map has this direct arithmetic implementation. -/
theorem GateChain.splice_wire_val {m n k l : ℕ} (base : GateChain m n)
    (suffix : GateChain k l) (wiring : Fin k → Fin n) (i : Fin l) :
    ((base.splice suffix wiring).2 i).val = spliceWireIndex k n (fun j => (wiring j).val) i.val := by
  induction suffix with
  | inputs => simp [splice, spliceWireIndex, i.isLt]
  | @append l prior gate ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hw := prior.wireCount_eq
      simp only [splice, gateCount, Fin.lastCases_last, Fin.val_last]
      simp only [spliceWireIndex, show ¬ l < k by omega, dite_false]
      change n + prior.gateCount = n + (l-k)
      omega
    · simp only [splice, gateCount, Fin.lastCases_castSucc, Fin.val_castSucc]
      exact ih j

/-- Literal gate records after direct arithmetic reference substitution. -/
def Gate.spliceRecord {k l : ℕ} (g : Gate l) (n : ℕ) (wiring : Fin k → ℕ) : GateRecord :=
  match g with
  | .fixed b => ⟨0,b.toNat,0⟩
  | .not a => ⟨1,spliceWireIndex k n wiring a.val,0⟩
  | .and a b => ⟨2,spliceWireIndex k n wiring a.val,spliceWireIndex k n wiring b.val⟩

/-- Traverse only the new template's gates; the base records are not revisited. -/
def GateChain.spliceRecords {k : ℕ} : {l : ℕ} → GateChain k l → ℕ → (Fin k → ℕ) → List GateRecord
  | _, .inputs, _, _ => []
  | _, .append prior gate, n, wiring => prior.spliceRecords n wiring ++ [gate.spliceRecord n wiring]

theorem GateChain.splice_records {m n k l : ℕ} (base : GateChain m n)
    (suffix : GateChain k l) (wiring : Fin k → Fin n) :
    (base.splice suffix wiring).1.records =
      base.records ++ suffix.spliceRecords n (fun j => (wiring j).val) := by
  induction suffix with
  | inputs => simp only [splice, spliceRecords, List.append_nil]
              rfl
  | append prior gate ih =>
    simp only [splice, records, ih, spliceRecords, List.append_assoc]
    congr 2
    cases gate <;> simp [Gate.relabel, Gate.toRecord, Gate.spliceRecord, splice_wire_val]

theorem GateChain.spliceRecords_length {k l : ℕ} (suffix : GateChain k l)
    (n : ℕ) (wiring : Fin k → ℕ) :
    (suffix.spliceRecords n wiring).length = suffix.gateCount := by
  induction suffix with
  | inputs => rfl
  | append prior gate ih => simp [spliceRecords, gateCount, ih]

end Autoformalization.ReLUQuadrature
