module

public import Autoformalization.ReLUQuadrature.WordGates
public import Autoformalization.ReLUQuadrature.WordArithmetic

/-! Literal addition of a finite block of MSB-first words. -/

public section

namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- Word-major primary wire order: word index first, then its MSB-first bit index. -/
@[expose] def wordWire {n B : ℕ} (i : Fin n) (j : Fin B) : Fin (n * B) :=
  finProdFinEquiv (i, j)

theorem wordWire_val {n B : ℕ} (i : Fin n) (j : Fin B) :
    (wordWire i j).val = j.val + B * i.val := rfl

/-- Select a complete word block from the primary input assignment. -/
@[expose] def inputWord {n B : ℕ} (input : Fin (n * B) → Bool) (i : Fin n) : Fin B → Bool :=
  fun j => input (wordWire i j)

/-- Relocate the lower n word blocks after skipping the first entire word. -/
@[expose] def tailWordWiring (n B : ℕ) (i : Fin (n * B)) : Fin ((n + 1) * B) :=
  wordWire (finProdFinEquiv.symm i).1.succ (finProdFinEquiv.symm i).2

theorem tailWordWiring_wordWire {n B : ℕ} (i : Fin n) (j : Fin B) :
    tailWordWiring n B (wordWire i j) = wordWire i.succ j := by
  simp only [tailWordWiring, wordWire, Equiv.symm_apply_apply]

theorem inputWord_tail {n B : ℕ} (input : Fin ((n + 1) * B) → Bool) (i : Fin n) :
    inputWord (fun j => input (tailWordWiring n B j)) i = inputWord input i.succ := by
  funext j
  simp only [inputWord, tailWordWiring_wordWire]

/-- Run a tail circuit on the tail word blocks of the larger primary input. -/
@[expose] def sumTail {n B : ℕ} (c : BooleanCircuit (n * B) B) :=
  c.compose (project (tailWordWiring n B))

/-- Connect original head-word wires and computed tail sum to a literal word adder. -/
@[expose] def sumStepWiring {n B : ℕ} (c : BooleanCircuit (n * B) B) :
    Fin (B + B) → Fin (sumTail c).wires :=
  Fin.addCases (fun j => (sumTail c).chain.inputWire (wordWire 0 j)) (sumTail c).outputs

/-- Append one actual whole-word adder to an existing tail-sum circuit. -/
@[expose] def sumStep {n B : ℕ} (c : BooleanCircuit (n * B) B) :
    BooleanCircuit ((n + 1) * B) B where
  wires := (sumTail c).wires + (addWords B).chain.gateCount
  chain := ((sumTail c).chain.splice (addWords B).chain (sumStepWiring c)).1
  outputs := fun j => ((sumTail c).chain.splice (addWords B).chain (sumStepWiring c)).2
    ((addWords B).outputs j)

theorem sumStep_gateCount {n B : ℕ} (c : BooleanCircuit (n * B) B) :
    (sumStep c).gateCount = c.gateCount + (16 * B + 1) := by
  change ((sumTail c).chain.splice (addWords B).chain (sumStepWiring c)).1.gateCount = _
  rw [GateChain.splice_gateCount]
  change (sumTail c).gateCount + (addWords B).gateCount = _
  rw [sumTail, compose_gateCount, project_gateCount, zero_add, addWords_gateCount]

theorem eval_sumStep {n B : ℕ} (c : BooleanCircuit (n * B) B)
    (input : Fin ((n + 1) * B) → Bool) :
    (sumStep c).eval input = (addWords B).eval (Fin.append (inputWord input 0)
      (c.eval (fun i => input (tailWordWiring n B i)))) := by
  funext j
  change ((sumTail c).chain.splice (addWords B).chain (sumStepWiring c)).1.eval input
    (((sumTail c).chain.splice (addWords B).chain (sumStepWiring c)).2 ((addWords B).outputs j)) = _
  rw [GateChain.splice_eval_suffix]
  change (addWords B).eval _ j = _
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [sumStepWiring, Fin.addCases_left, Fin.append_left]
    exact GateChain.eval_inputWire _ _ _
  · simp only [sumStepWiring, Fin.addCases_right, Fin.append_right]
    change (sumTail c).eval input b = _
    rw [sumTail, eval_compose]
    rfl

/-- Positive-width recursion with one shared false base wire. -/
@[expose] def sumWordsPositive (B : ℕ) : (n : ℕ) → BooleanCircuit (n * (B + 1)) (B + 1)
  | 0 =>
      { wires := 0 * (B + 1) + 1
        chain := GateChain.inputs.append (.fixed false)
        outputs := fun _ => Fin.last (0 * (B + 1)) }
  | n + 1 => sumStep (sumWordsPositive B n)

/-- Add n word blocks modulo 2^B, with all words using the same fixed width. -/
@[expose] def sumWords (n : ℕ) : (B : ℕ) → BooleanCircuit (n * B) B
  | 0 => project Fin.elim0
  | B + 1 => sumWordsPositive B n

theorem sumWords_zero_width_gateCount (n : ℕ) : (sumWords n 0).gateCount = 0 := rfl

theorem sumWords_gateCount (n B : ℕ) :
    (sumWords n (B + 1)).gateCount = n * (16 * (B + 1) + 1) + 1 := by
  induction n with
  | zero => simp only [Nat.zero_mul]; rfl
  | succ n ih =>
      change (sumStep (sumWords n (B + 1))).gateCount = _
      rw [sumStep_gateCount, ih]
      ring

theorem sumWords_gateCount_le (n B : ℕ) : (sumWords n B).gateCount ≤ 17 * n * B + 1 := by
  cases B with
  | zero => simp [sumWords_zero_width_gateCount]
  | succ B =>
      rw [sumWords_gateCount]
      nlinarith

theorem eval_sumWords_succ (n B : ℕ) (input : Fin ((n + 1) * (B + 1)) → Bool) :
    (sumWords (n + 1) (B + 1)).eval input =
      (addWords (B + 1)).eval (Fin.append (inputWord input 0)
        ((sumWords n (B + 1)).eval (fun i => input (tailWordWiring n (B + 1) i)))) :=
  eval_sumStep (sumWords n (B + 1)) input

theorem sumWords_value (n B : ℕ) (input : Fin (n * B) → Bool) :
    bitsValue ((sumWords n B).eval input) =
      (∑ i : Fin n, bitsValue (inputWord input i)) % 2 ^ B := by
  cases B with
  | zero => simp only [bitsValue_zero, Finset.sum_const_zero, pow_zero, Nat.zero_mod]
  | succ B =>
      induction n with
      | zero =>
          simp [sumWords, sumWordsPositive, eval, GateChain.eval, Gate.eval, bitsValue]
      | succ n ih =>
          rw [eval_sumWords_succ, addWords_value]
          simp only [Fin.append_left, Fin.append_right]
          rw [ih]
          simp only [inputWord_tail]
          rw [Fin.sum_univ_succ, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

end Autoformalization.ReLUQuadrature.BooleanCircuit
