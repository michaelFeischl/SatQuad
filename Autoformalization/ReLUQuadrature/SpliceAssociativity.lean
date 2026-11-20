module

public import Autoformalization.ReLUQuadrature.SpliceRecords

/-! Exact numeric wire and record composition for the existing dependent circuit splice. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Substituting a spliced wire twice is the direct substitution at the combined gate offset. -/
theorem spliceWireIndex_comp {m k : ℕ} (n N : ℕ) (hmn : m ≤ n)
    (outer : Fin m → ℕ) (inner : Fin k → Fin n) (i : ℕ) :
    spliceWireIndex m N outer (spliceWireIndex k n (fun j => (inner j).val) i) =
      spliceWireIndex k (N + (n - m)) (fun j => spliceWireIndex m N outer (inner j).val) i := by
  by_cases hi : i < k
  · simp [spliceWireIndex, hi]
  · have hn : ¬ n + (i - k) < m := by omega
    simp only [spliceWireIndex, hi, ↓reduceDIte, hn]
    omega

/-- Nested actual dependent splice maps obey the direct arithmetic substitution formula. -/
theorem GateChain.splice_spliceWireIndex {m n k l : ℕ} (base : GateChain m n)
    (suffix : GateChain k l) (wiring : Fin k → Fin n) (N : ℕ) (outer : Fin m → ℕ) (i : Fin l) :
    spliceWireIndex m N outer ((base.splice suffix wiring).2 i).val =
      spliceWireIndex k (N + base.gateCount) (fun j => spliceWireIndex m N outer (wiring j).val) i.val := by
  have hw := base.wireCount_eq
  rw [splice_wire_val, spliceWireIndex_comp n N (by omega)]
  congr 1
  omega

/-- Record substitution follows the actual wire map returned by a preceding splice. -/
theorem Gate.spliceRecord_relabel_splice {m n k l : ℕ} (base : GateChain m n)
    (suffix : GateChain k l) (wiring : Fin k → Fin n) (g : Gate l)
    (N : ℕ) (outer : Fin m → ℕ) :
    (g.relabel (base.splice suffix wiring).2).spliceRecord N outer =
      g.spliceRecord (N + base.gateCount)
        (fun j => spliceWireIndex m N outer (wiring j).val) := by
  cases g <;> simp only [Gate.relabel, Gate.spliceRecord, GateChain.splice_spliceWireIndex]

/-- The actual new-record suffix is associative, preserving the entire earlier base prefix. -/
theorem GateChain.splice_spliceRecords {m n k l : ℕ} (base : GateChain m n)
    (suffix : GateChain k l) (wiring : Fin k → Fin n) (N : ℕ) (outer : Fin m → ℕ) :
    (base.splice suffix wiring).1.spliceRecords N outer = base.spliceRecords N outer ++
      suffix.spliceRecords (N + base.gateCount) (fun j => spliceWireIndex m N outer (wiring j).val) := by
  induction suffix with
  | inputs => simp only [splice, spliceRecords, List.append_nil]; rfl
  | append prior gate ih =>
    simp only [splice, spliceRecords, ih, List.append_assoc, Gate.spliceRecord_relabel_splice]

end Autoformalization.ReLUQuadrature
