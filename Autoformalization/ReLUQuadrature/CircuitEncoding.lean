module

public import Autoformalization.ReLUQuadrature.GateEncoding

/-!
# Full gate-chain Tseytin encoding

Every appended gate contributes its complete CNF equivalence, while previous
clauses are relabelled into the enlarged wire carrier. Consequently every
input assignment has exactly one satisfying extension to all circuit wires.
-/

public section

namespace Autoformalization.ReLUQuadrature

namespace GateChain

/-- The unchanged position of a primary input in the full wire carrier. -/
@[expose] def inputWire {m : ℕ} : {n : ℕ} → GateChain m n → Fin m → Fin n
  | _, .inputs, i => i
  | _, .append previous _, i => (previous.inputWire i).castSucc

/-- Conjoin every gate's full equivalence, preserving all earlier wire references. -/
@[expose] def toCNF {m : ℕ} : {n : ℕ} → GateChain m n → Std.Sat.CNF (Fin n)
  | _, .inputs => .empty
  | _, .append previous gate =>
      previous.toCNF.relabel Fin.castSucc ++ gate.toCNF

/-- The gate-chain formula counts assignments to all primary and auxiliary wires. -/
@[expose] def toCountingCNF {m n : ℕ} (chain : GateChain m n) : CountingCNF where
  numVars := n
  formula := chain.toCNF

theorem inputWire_val {m n : ℕ} (chain : GateChain m n) (i : Fin m) :
    (chain.inputWire i).val = i.val := by
  induction chain with
  | inputs => rfl
  | append previous gate ih => exact ih

theorem eval_append_castSucc {m n : ℕ} (previous : GateChain m n) (gate : Gate n)
    (input : Fin m → Bool) (i : Fin n) :
    (previous.append gate).eval input i.castSucc = previous.eval input i := by
  simp only [eval, Fin.val_castSucc, dite_eq_left i.isLt]

theorem eval_append_last {m n : ℕ} (previous : GateChain m n) (gate : Gate n)
    (input : Fin m → Bool) :
    (previous.append gate).eval input (Fin.last n) = gate.eval (previous.eval input) := by
  simp only [eval, Fin.val_last, dite_eq_right (Nat.lt_irrefl n)]

/-- Evaluation retains every primary input, including unused inputs. -/
theorem eval_inputWire {m n : ℕ} (chain : GateChain m n) (input : Fin m → Bool)
    (i : Fin m) : chain.eval input (chain.inputWire i) = input i := by
  induction chain with
  | inputs => rfl
  | append previous gate ih =>
      exact (eval_append_castSucc previous gate input _).trans ih

/-- Satisfying assignments are exactly the complete evaluations of their primary inputs. -/
theorem toCNF_eval_eq_true_iff {m n : ℕ} (chain : GateChain m n)
    (assignment : Fin n → Bool) :
    chain.toCNF.eval assignment = true ↔
      assignment = chain.eval (fun i => assignment (chain.inputWire i)) := by
  induction chain with
  | inputs => simp only [toCNF, Std.Sat.CNF.eval_empty, inputWire, eval]
  | @append n previous gate ih =>
      rw [toCNF, Std.Sat.CNF.eval_append, Bool.and_eq_true,
        Std.Sat.CNF.eval_relabel, ih, Gate.toCNF_eval_eq_true_iff]
      constructor
      · rintro ⟨hprevious, hlast⟩
        apply funext
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [eval_append_last]
          exact hlast.trans (congrArg gate.eval hprevious)
        · rw [eval_append_castSucc]
          exact congrFun hprevious j
      · intro h
        constructor
        · apply funext
          intro i
          exact (congrFun h i.castSucc).trans (eval_append_castSucc previous gate _ i)
        · have hprevious : (fun i => assignment i.castSucc) =
              previous.eval (fun i => assignment ((previous.inputWire i).castSucc)) := by
            apply funext
            intro i
            exact (congrFun h i.castSucc).trans (eval_append_castSucc previous gate _ i)
          exact ((congrFun h (Fin.last n)).trans (eval_append_last previous gate _)).trans
            (congrArg gate.eval hprevious.symm)

/-- The actual circuit evaluation satisfies all of its gate-equivalence clauses. -/
theorem toCNF_eval_eval {m n : ℕ} (chain : GateChain m n) (input : Fin m → Bool) :
    chain.toCNF.eval (chain.eval input) = true := by
  apply (chain.toCNF_eval_eq_true_iff _).mpr
  congr 1
  funext i
  exact (chain.eval_inputWire input i).symm

/-- Fixed primary inputs have exactly one satisfying assignment to all declared wires. -/
theorem existsUnique_extension {m n : ℕ} (chain : GateChain m n) (input : Fin m → Bool) :
    ∃! assignment : Fin n → Bool,
      (∀ i : Fin m, assignment (chain.inputWire i) = input i) ∧
      chain.toCNF.eval assignment = true := by
  refine ⟨chain.eval input, ⟨chain.eval_inputWire input, chain.toCNF_eval_eval input⟩, ?_⟩
  intro assignment h
  have hinput : (fun i => assignment (chain.inputWire i)) = input := funext h.1
  exact (chain.toCNF_eval_eq_true_iff assignment).mp h.2 |>.trans
    (congrArg chain.eval hinput)

/-- The full chain emits at most three clauses per gate. -/
theorem toCNF_numClauses_le {m n : ℕ} (chain : GateChain m n) :
    chain.toCNF.clauses.size ≤ 3 * chain.gateCount := by
  induction chain with
  | inputs => exact Nat.le_refl 0
  | append previous gate ih =>
      simp only [toCNF, Std.Sat.CNF.Internal.clauses_append, Array.size_append,
        Std.Sat.CNF.relabel, Array.size_map, gateCount, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add ih gate.toCNF_numClauses_le

/-- Relabelling and adjoining full gate equivalences preserves clause width three. -/
theorem toCNF_clause_size_le {m n : ℕ} (chain : GateChain m n)
    (clause : Std.Sat.CNF.Clause (Fin n))
    (hclause : clause ∈ chain.toCNF.clauses.toList) : clause.size ≤ 3 := by
  induction chain with
  | inputs =>
      simp only [toCNF, Std.Sat.CNF.empty, Array.toList_empty, List.not_mem_nil] at hclause
  | append previous gate ih =>
      have hmem : clause ∈ previous.toCNF.relabel Fin.castSucc ++ gate.toCNF :=
        Std.Sat.CNF.Internal.mem_iff.mpr (Array.mem_toList_iff.mp hclause)
      rcases Std.Sat.CNF.mem_append.mp hmem with hprevious | hgate
      · have hmap : clause ∈ previous.toCNF.clauses.map
            (Std.Sat.CNF.Clause.relabel Fin.castSucc) :=
          Std.Sat.CNF.Internal.mem_iff.mp hprevious
        rcases Array.mem_map.mp hmap with ⟨old, hold, rfl⟩
        simpa only [Std.Sat.CNF.Clause.Internal.size_eq_size_atoms,
          Std.Sat.CNF.Clause.relabel, Array.size_map] using
          ih old (Array.mem_toList_iff.mpr hold)
      · exact gate.toCNF_clause_size_le clause
          (Array.mem_toList_iff.mpr (Std.Sat.CNF.Internal.mem_iff.mp hgate))

end GateChain

end Autoformalization.ReLUQuadrature
