module

public import Autoformalization.ReLUQuadrature.Comparator
public import Autoformalization.ReLUQuadrature.ThresholdCounting
public import Autoformalization.ReLUQuadrature.Semantics.NetworkGridFloor

/-! Construct the actual threshold circuit and count-preserving CNF from an evaluation circuit. -/

public section

namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- Add threshold primary inputs, evaluate the old circuit on grid bits, and compare t<output. -/
@[expose] def thresholdCircuit {m k : ℕ} (c : BooleanCircuit m k) : BooleanCircuit (m + k) 1 :=
  let lifted := c.compose (project (fun i : Fin m => i.castAdd k))
  let wiring : Fin (k + k) → Fin lifted.wires :=
    Fin.addCases (fun i : Fin k => lifted.chain.inputWire (i.natAdd m)) lifted.outputs
  let result := lifted.chain.splice (lessThanCircuit k).chain wiring
  { wires := lifted.wires + (lessThanCircuit k).chain.gateCount
    chain := result.1
    outputs := fun _ => result.2 ((lessThanCircuit k).outputs 0) }

theorem eval_thresholdCircuit {m k : ℕ} (c : BooleanCircuit m k)
    (input : Fin (m + k) → Bool) :
    c.thresholdCircuit.eval input 0 =
      decide (bitsValue (fun i : Fin k => input (i.natAdd m)) <
        bitsValue (c.eval (fun i : Fin m => input (i.castAdd k)))) := by
  let lifted := c.compose (project (fun i : Fin m => i.castAdd k))
  let wiring : Fin (k + k) → Fin lifted.wires :=
    Fin.addCases (fun i : Fin k => lifted.chain.inputWire (i.natAdd m)) lifted.outputs
  change (lifted.chain.splice (lessThanCircuit k).chain wiring).1.eval input
    ((lifted.chain.splice (lessThanCircuit k).chain wiring).2 ((lessThanCircuit k).outputs 0)) = _
  rw [GateChain.splice_eval_suffix]
  change (lessThanCircuit k).eval (fun i => lifted.chain.eval input (wiring i)) 0 = _
  rw [eval_lessThanCircuit]
  congr 2
  · apply congrArg bitsValue
    funext i
    simp only [wiring, Fin.addCases_left]
    exact lifted.chain.eval_inputWire input _
  · apply congrArg bitsValue
    simp only [wiring, Fin.addCases_right]
    change lifted.eval input = c.eval (fun i => input (i.castAdd k))
    dsimp only [lifted]
    rw [eval_compose]
    rfl

theorem thresholdCircuit_gateCount {m k : ℕ} (c : BooleanCircuit m k) :
    c.thresholdCircuit.gateCount = c.gateCount + (17 * k + 1) := by
  change ((c.compose (project (fun i : Fin m => i.castAdd k))).chain.splice
    (lessThanCircuit k).chain _).1.gateCount = _
  rw [GateChain.splice_gateCount]
  change (c.compose (project (fun i : Fin m => i.castAdd k))).gateCount +
    (lessThanCircuit k).gateCount = _
  rw [compose_gateCount, project_gateCount, Nat.zero_add, lessThanCircuit_gateCount]

/-- Full equivalences for the actual threshold circuit and its asserted output. -/
@[expose] def countingCNF {m k : ℕ} (c : BooleanCircuit m k) : CountingCNF :=
  c.thresholdCircuit.acceptingCNF

theorem countingCNF_modelCount {m k : ℕ} (c : BooleanCircuit m k) :
    c.countingCNF.modelCount =
      ∑ j : Fin (2 ^ m), bitsValue (c.eval ((bitsEquivFin m).symm j)) := by
  apply c.thresholdCircuit.modelCount_eq_sum_of_threshold
  · intro j
    exact (bitsValue_lt_two_pow _).le
  · intro input
    rw [eval_thresholdCircuit]
    simp only [decide_eq_true_eq, Equiv.symm_apply_apply]
    rfl

theorem countingCNF_numVars {m k : ℕ} (c : BooleanCircuit m k) :
    c.countingCNF.numVars = m + k + (c.gateCount + (17 * k + 1)) := by
  rw [countingCNF, acceptingCNF_numVars, thresholdCircuit_gateCount]

theorem countingCNF_numClauses_le {m k : ℕ} (c : BooleanCircuit m k) :
    c.countingCNF.formula.clauses.size ≤ 3 * (c.gateCount + (17 * k + 1)) + 1 := by
  simpa only [thresholdCircuit_gateCount, countingCNF] using c.thresholdCircuit.acceptingCNF_numClauses_le

theorem countingCNF_clause_size_le {m k : ℕ} (c : BooleanCircuit m k)
    (clause : Std.Sat.CNF.Clause (Fin c.countingCNF.numVars))
    (h : clause ∈ c.countingCNF.formula.clauses.toList) : clause.size ≤ 3 :=
  c.thresholdCircuit.acceptingCNF_clause_size_le clause h

/-- A correct grid circuit supplies the exact count identity for this same concrete CNF. -/
theorem countingCNF_count_of_grid_correct (Φ : Network) (m k : ℕ) (c : BooleanCircuit m k)
    (hcorrect : ∀ input : Fin m → Bool,
      (bitsValue (c.eval input) : ℤ) =
        ⌊(2 : ℝ) ^ k * Φ.realize ((bitsValue input : ℝ) / (2 : ℝ) ^ m)⌋) :
    (c.countingCNF.modelCount : ℤ) = ∑ j : Fin (2 ^ m), Φ.gridFloor m k j := by
  rw [countingCNF_modelCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [bitsValue_bitsEquivFin_symm, Network.gridFloor, Network.gridValue] using
    hcorrect ((bitsEquivFin m).symm j)

end Autoformalization.ReLUQuadrature.BooleanCircuit
