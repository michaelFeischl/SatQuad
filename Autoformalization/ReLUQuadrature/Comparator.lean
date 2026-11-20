module

public import Autoformalization.ReLUQuadrature.ArithmeticGates
public import Autoformalization.ReLUQuadrature.BitWordLemmas

/-! A literal MSB-first comparator with exactly seventeen gates per bit. -/

public section

namespace Autoformalization.ReLUQuadrature

namespace BooleanCircuit

/-- Invert the first of three input ports, preserving the other two. -/
@[expose] def invertFirst : BooleanCircuit 3 3 where
  wires := 4
  chain := GateChain.inputs.append (.not 0)
  outputs := ![3, 1, 2]

/-- The carry of (!a)+b+lowLess implements lexicographic comparison. -/
@[expose] def headCompareCell : BooleanCircuit 3 1 :=
  (project (fun _ : Fin 1 => (1 : Fin 2))).compose (fullAdder.compose invertFirst)

theorem headCompareCell_gateCount : headCompareCell.gateCount = 17 := by
  simp only [headCompareCell, compose_gateCount, project_gateCount, fullAdder_gateCount]
  rfl

theorem eval_invertFirst : ∀ (input : Fin 3 → Bool),
    invertFirst.eval input = ![!input 0, input 1, input 2] := by decide

theorem eval_headCompareCell (input : Fin 3 → Bool) :
    headCompareCell.eval input 0 =
      ((!input 0 && input 1) || ((input 0 == input 1) && input 2)) := by
  simp only [headCompareCell, eval_compose, eval_project, eval_fullAdder, eval_invertFirst]
  cases input 0 <;> cases input 1 <;> cases input 2 <;> decide

/-- Select both lower-bit tails from two concatenated MSB-first words. -/
@[expose] def tailInputWiring (k : ℕ) : Fin (k + k) → Fin ((k + 1) + (k + 1)) :=
  Fin.addCases (fun i : Fin k => i.succ.castAdd (k + 1))
    (fun i : Fin k => Fin.natAdd (k + 1) i.succ)

/-- Compare two width-k words, first word followed by second word at the inputs. -/
@[expose] def lessThanCircuit : (k : ℕ) → BooleanCircuit (k + k) 1
  | 0 => ofGate (.fixed false)
  | k + 1 =>
      let low := (lessThanCircuit k).compose (project (tailInputWiring k))
      let wiring : Fin 3 → Fin low.wires :=
        ![low.chain.inputWire ((0 : Fin (k + 1)).castAdd (k + 1)),
          low.chain.inputWire (Fin.natAdd (k + 1) (0 : Fin (k + 1))), low.outputs 0]
      let result := low.chain.splice headCompareCell.chain wiring
      { wires := low.wires + headCompareCell.chain.gateCount
        chain := result.1
        outputs := fun _ => result.2 (headCompareCell.outputs 0) }

theorem lessThanCircuit_gateCount (k : ℕ) : (lessThanCircuit k).gateCount = 17 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change ((lessThanCircuit k).compose (project (tailInputWiring k))).chain.splice
        headCompareCell.chain _ |>.1.gateCount = _
      rw [GateChain.splice_gateCount]
      change ((lessThanCircuit k).compose (project (tailInputWiring k))).gateCount +
        headCompareCell.gateCount = _
      rw [compose_gateCount, project_gateCount, zero_add, ih, headCompareCell_gateCount]
      omega

theorem lessThanCircuit_succ_eval (k : ℕ) (input : Fin ((k + 1) + (k + 1)) → Bool) :
    (lessThanCircuit (k + 1)).eval input 0 =
      headCompareCell.eval
        ![input ((0 : Fin (k + 1)).castAdd (k + 1)),
          input (Fin.natAdd (k + 1) (0 : Fin (k + 1))),
          (lessThanCircuit k).eval (fun i => input (tailInputWiring k i)) 0] 0 := by
  let low := (lessThanCircuit k).compose (project (tailInputWiring k))
  let wiring : Fin 3 → Fin low.wires :=
    ![low.chain.inputWire ((0 : Fin (k + 1)).castAdd (k + 1)),
      low.chain.inputWire (Fin.natAdd (k + 1) (0 : Fin (k + 1))), low.outputs 0]
  change (low.chain.splice headCompareCell.chain wiring).1.eval input
    ((low.chain.splice headCompareCell.chain wiring).2 (headCompareCell.outputs 0)) = _
  rw [GateChain.splice_eval_suffix]
  change headCompareCell.eval _ 0 = _
  congr 1
  funext i
  fin_cases i
  · exact GateChain.eval_inputWire _ _ _
  · exact GateChain.eval_inputWire _ _ _
  · change ((lessThanCircuit k).compose (project (tailInputWiring k))).eval input 0 = _
    rw [eval_compose]
    rfl

theorem lessThanCircuit_gateCount_le (k : ℕ) :
    (lessThanCircuit k).gateCount ≤ 17 * (k + 1) := by
  rw [lessThanCircuit_gateCount]
  omega

/-- The comparator returns the exact strict order of the two frozen MSB-first words. -/
theorem eval_lessThanCircuit (k : ℕ) (input : Fin (k + k) → Bool) :
    (lessThanCircuit k).eval input 0 =
      decide (bitsValue (fun i : Fin k => input (i.castAdd k)) <
        bitsValue (fun i : Fin k => input (Fin.natAdd k i))) := by
  induction k with
  | zero => simp [lessThanCircuit, eval_ofGate, Gate.eval, bitsValue_zero]
  | succ k ih =>
      rw [lessThanCircuit_succ_eval, eval_headCompareCell]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      rw [ih]
      simp only [tailInputWiring, Fin.addCases_left, Fin.addCases_right]
      apply Bool.eq_iff_iff.mpr
      simp [bitsValue_lt_iff]

theorem eval_lessThanCircuit_append (k : ℕ) (a b : Fin k → Bool) :
    (lessThanCircuit k).eval (Fin.append a b) 0 = decide (bitsValue a < bitsValue b) := by
  rw [eval_lessThanCircuit]
  simp only [Fin.append_left, Fin.append_right]

end BooleanCircuit

end Autoformalization.ReLUQuadrature
