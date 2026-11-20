module

public import Autoformalization.ReLUQuadrature.Semantics.CountingCNF

/-!
# Full CNF equivalences for one Boolean gate

The new gate value occupies the last variable of `Fin (n + 1)`; existing
wires are included by `Fin.castSucc`. These are literal Tseytin clauses for
the fixed, NOT and AND gates, including fixed gates with no input wires.
-/

public section

namespace Autoformalization.ReLUQuadrature

namespace Gate

/-- Full CNF equivalence for a gate, with its output stored in the last variable. -/
@[expose] def toCNF {n : ℕ} : Gate n → Std.Sat.CNF (Fin (n + 1))
  | .fixed value =>
      Std.Sat.CNF.empty |>.add (Std.Sat.CNF.Clause.empty.add (Fin.last n) value)
  | .not wire =>
      Std.Sat.CNF.empty
        |>.add ((Std.Sat.CNF.Clause.empty.add (Fin.last n) true).add wire.castSucc true)
        |>.add ((Std.Sat.CNF.Clause.empty.add (Fin.last n) false).add wire.castSucc false)
  | .and left right =>
      Std.Sat.CNF.empty
        |>.add ((Std.Sat.CNF.Clause.empty.add (Fin.last n) false).add left.castSucc true)
        |>.add ((Std.Sat.CNF.Clause.empty.add (Fin.last n) false).add right.castSucc true)
        |>.add (((Std.Sat.CNF.Clause.empty.add (Fin.last n) true).add left.castSucc false).add
          right.castSucc false)

/-- The same literal formula together with all its declared variables. -/
@[expose] def toCountingCNF {n : ℕ} (g : Gate n) : CountingCNF where
  numVars := n + 1
  formula := g.toCNF

/-- The clauses hold exactly when the new variable is the gate's Boolean value. -/
theorem toCNF_eval_eq_true_iff {n : ℕ} (g : Gate n) (assignment : Fin (n + 1) → Bool) :
    g.toCNF.eval assignment = true ↔
      assignment (Fin.last n) = g.eval (fun i => assignment i.castSucc) := by
  cases g with
  | fixed value =>
      simp only [toCNF, eval, Std.Sat.CNF.eval_add, Std.Sat.CNF.eval_empty,
        Std.Sat.CNF.Clause.eval_add, Std.Sat.CNF.Clause.eval_empty]
      cases value <;> cases assignment (Fin.last n) <;> decide
  | not wire =>
      simp only [toCNF, eval, Std.Sat.CNF.eval_add, Std.Sat.CNF.eval_empty,
        Std.Sat.CNF.Clause.eval_add, Std.Sat.CNF.Clause.eval_empty]
      cases assignment (Fin.last n) <;> cases assignment wire.castSucc <;> decide
  | and left right =>
      simp only [toCNF, eval, Std.Sat.CNF.eval_add, Std.Sat.CNF.eval_empty,
        Std.Sat.CNF.Clause.eval_add, Std.Sat.CNF.Clause.eval_empty]
      cases assignment (Fin.last n) <;> cases assignment left.castSucc <;>
        cases assignment right.castSucc <;> decide

/-- Each full gate equivalence contributes at most three clauses. -/
theorem toCNF_numClauses_le {n : ℕ} (g : Gate n) : g.toCNF.clauses.size ≤ 3 := by
  cases g <;>
    simp only [toCNF, Std.Sat.CNF.add, Std.Sat.CNF.empty, Array.size_push,
      Array.size_empty] <;> decide

/-- Every emitted clause has at most three literals. -/
theorem toCNF_clause_size_le {n : ℕ} (g : Gate n)
    (clause : Std.Sat.CNF.Clause (Fin (n + 1)))
    (hclause : clause ∈ g.toCNF.clauses.toList) : clause.size ≤ 3 := by
  have hmem : clause ∈ g.toCNF :=
    Std.Sat.CNF.Internal.mem_iff.mpr (Array.mem_toList_iff.mp hclause)
  cases g with
  | fixed value =>
      simp only [toCNF, Std.Sat.CNF.mem_add, Std.Sat.CNF.not_mem_empty, or_false] at hmem
      subst clause
      simp only [Std.Sat.CNF.Clause.size_add, Std.Sat.CNF.Clause.size_empty]
      decide
  | not wire =>
      simp only [toCNF, Std.Sat.CNF.mem_add, Std.Sat.CNF.not_mem_empty, or_false] at hmem
      rcases hmem with rfl | rfl <;>
        simp only [Std.Sat.CNF.Clause.size_add, Std.Sat.CNF.Clause.size_empty] <;> decide
  | and left right =>
      simp only [toCNF, Std.Sat.CNF.mem_add, Std.Sat.CNF.not_mem_empty, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;>
        simp only [Std.Sat.CNF.Clause.size_add, Std.Sat.CNF.Clause.size_empty] <;> decide

end Gate

end Autoformalization.ReLUQuadrature
