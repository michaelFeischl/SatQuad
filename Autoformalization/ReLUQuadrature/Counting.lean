module

public import Autoformalization.ReLUQuadrature.CircuitEncoding
public import Autoformalization.ReLUQuadrature.Semantics.CountingCNFModelCount

/-! An asserted circuit output preserves the exact number of accepting primary inputs. -/

public section

namespace Autoformalization.ReLUQuadrature

namespace GateChain

theorem wireCount_eq {m n : ℕ} (chain : GateChain m n) : n = m + chain.gateCount := by
  induction chain with
  | inputs => simp only [gateCount, Nat.add_zero]
  | append previous gate ih => simp only [gateCount]; omega

end GateChain

namespace BooleanCircuit

/-- Full gate equivalences followed by the positive unit assertion of the sole output. -/
@[expose] def acceptingCNF {m : ℕ} (c : BooleanCircuit m 1) : CountingCNF where
  numVars := c.wires
  formula := c.chain.toCNF.add (Std.Sat.CNF.Clause.empty.add (c.outputs 0) true)

theorem acceptingCNF_eval_iff {m : ℕ} (c : BooleanCircuit m 1)
    (a : Fin c.wires → Bool) :
    c.acceptingCNF.formula.eval a = true ↔
      c.chain.toCNF.eval a = true ∧ a (c.outputs 0) = true := by
  simp [acceptingCNF, Std.Sat.CNF.eval_add, Std.Sat.CNF.Clause.eval_add,
    Std.Sat.CNF.Clause.eval_empty, and_comm]

/-- Restriction to primary inputs is a bijection from satisfying full assignments. -/
@[expose] def acceptingAssignmentsEquiv {m : ℕ} (c : BooleanCircuit m 1) :
    {a : Fin c.wires → Bool // c.acceptingCNF.formula.eval a = true} ≃
      {input : Fin m → Bool // c.eval input 0 = true} where
  toFun a := ⟨fun i => a.val (c.chain.inputWire i), by
    have ha := (c.acceptingCNF_eval_iff a.val).mp a.property
    have he := (c.chain.toCNF_eval_eq_true_iff a.val).mp ha.1
    exact (congrFun he (c.outputs 0)).symm.trans ha.2⟩
  invFun input := ⟨c.chain.eval input.val, by
    exact (c.acceptingCNF_eval_iff _).mpr ⟨c.chain.toCNF_eval_eval _, input.property⟩⟩
  left_inv a := by
    apply Subtype.ext
    exact ((c.chain.toCNF_eval_eq_true_iff a.val).mp
      ((c.acceptingCNF_eval_iff _).mp a.property).1).symm
  right_inv input := by
    apply Subtype.ext
    funext i
    exact c.chain.eval_inputWire input.val i

/-- All declared inputs, including unused inputs, contribute their correct multiplicity. -/
theorem acceptingCNF_modelCount {m : ℕ} (c : BooleanCircuit m 1) :
    c.acceptingCNF.modelCount =
      (Finset.univ.filter fun input : Fin m → Bool => c.eval input 0 = true).card := by
  unfold CountingCNF.modelCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr c.acceptingAssignmentsEquiv

theorem acceptingCNF_numVars {m : ℕ} (c : BooleanCircuit m 1) :
    c.acceptingCNF.numVars = m + c.gateCount := c.chain.wireCount_eq

theorem acceptingCNF_numClauses_le {m : ℕ} (c : BooleanCircuit m 1) :
    c.acceptingCNF.formula.clauses.size ≤ 3 * c.gateCount + 1 := by
  change (c.chain.toCNF.add _).clauses.size ≤ 3 * c.gateCount + 1
  simpa only [Std.Sat.CNF.add, Array.size_push, gateCount] using
    Nat.add_le_add_right c.chain.toCNF_numClauses_le 1

theorem acceptingCNF_clause_size_le {m : ℕ} (c : BooleanCircuit m 1)
    (clause : Std.Sat.CNF.Clause (Fin c.wires))
    (h : clause ∈ c.acceptingCNF.formula.clauses.toList) : clause.size ≤ 3 := by
  change clause ∈ (c.chain.toCNF.clauses.push _).toList at h
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at h
  rcases h with h | rfl
  · exact c.chain.toCNF_clause_size_le _ h
  · simp only [Std.Sat.CNF.Clause.size_add, Std.Sat.CNF.Clause.size_empty]
    decide

end BooleanCircuit
end Autoformalization.ReLUQuadrature
