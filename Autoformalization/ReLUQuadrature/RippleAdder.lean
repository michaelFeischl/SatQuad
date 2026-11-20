module

public import Autoformalization.ReLUQuadrature.ArithmeticGates
public import Autoformalization.ReLUQuadrature.BitWordLemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Literal ripple addition of two MSB-first words, with explicit carry ports. -/

public section
namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- Left input word occupies the first block of primary wires. -/
@[expose] def rippleLeftWire (B : ℕ) (i : Fin B) : Fin (B + B + 1) :=
  (i.castAdd B).castSucc

/-- Right input word occupies the second block; the final wire is carry-in. -/
@[expose] def rippleRightWire (B : ℕ) (i : Fin B) : Fin (B + B + 1) :=
  (i.natAdd B).castSucc

/-- Delete both most significant bits, retaining the final carry-in wire. -/
@[expose] def rippleTailWiring (B : ℕ) : Fin (B + B + 1) → Fin ((B + 1) + (B + 1) + 1) :=
  Fin.lastCases (Fin.last ((B + 1) + (B + 1)))
    (Fin.addCases (fun i => rippleLeftWire (B + 1) i.succ)
      (fun i => rippleRightWire (B + 1) i.succ))

/-- Run the lower-bit adder while preserving all original primary wires. -/
@[expose] def rippleLower {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1)) :=
  c.compose (project (rippleTailWiring B))

/-- The top cell receives both original MSBs and the actual low-word carry. -/
@[expose] def rippleCellWiring {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1)) :
    Fin 3 → Fin (rippleLower c).wires :=
  ![(rippleLower c).chain.inputWire (rippleLeftWire (B + 1) 0),
    (rippleLower c).chain.inputWire (rippleRightWire (B + 1) 0),
    (rippleLower c).outputs (Fin.last B)]

/-- Append one literal full adder after the lower word; the last output is carry. -/
@[expose] def rippleStep {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1)) :
    BooleanCircuit ((B + 1) + (B + 1) + 1) ((B + 1) + 1) where
  wires := (rippleLower c).wires + fullAdder.chain.gateCount
  chain := ((rippleLower c).chain.splice fullAdder.chain (rippleCellWiring c)).1
  outputs := Fin.lastCases
    (((rippleLower c).chain.splice fullAdder.chain (rippleCellWiring c)).2 (fullAdder.outputs 1))
    (Fin.cases
      (((rippleLower c).chain.splice fullAdder.chain (rippleCellWiring c)).2 (fullAdder.outputs 0))
      (fun i => ((rippleLower c).outputs i.castSucc).castAdd fullAdder.chain.gateCount))

/-- Zero-width addition forwards carry-in; each additional bit adds one full adder. -/
@[expose] def rippleAdder : (B : ℕ) → BooleanCircuit (B + B + 1) (B + 1)
  | 0 => project id
  | B + 1 => rippleStep (rippleAdder B)

theorem rippleLower_eval {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (input : Fin ((B + 1) + (B + 1) + 1) → Bool) :
    (rippleLower c).eval input = c.eval (fun i => input (rippleTailWiring B i)) := by
  rw [rippleLower, eval_compose]
  rfl

theorem rippleCellWiring_eval {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (input : Fin ((B + 1) + (B + 1) + 1) → Bool) :
    (fun i => (rippleLower c).chain.eval input (rippleCellWiring c i)) =
      ![input (rippleLeftWire (B + 1) 0), input (rippleRightWire (B + 1) 0),
        c.eval (fun i => input (rippleTailWiring B i)) (Fin.last B)] := by
  funext i
  fin_cases i
  · exact (rippleLower c).chain.eval_inputWire input _
  · exact (rippleLower c).chain.eval_inputWire input _
  · exact congrFun (rippleLower_eval c input) (Fin.last B)

theorem rippleStep_eval {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1))
    (input : Fin ((B + 1) + (B + 1) + 1) → Bool) :
    (rippleStep c).eval input =
      let low := c.eval (fun i => input (rippleTailWiring B i))
      let cell := fullAdder.eval
        ![input (rippleLeftWire (B + 1) 0), input (rippleRightWire (B + 1) 0), low (Fin.last B)]
      Fin.lastCases (cell 1) (Fin.cases (cell 0) (fun i => low i.castSucc)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [eval, rippleStep, Fin.lastCases_last]
    rw [GateChain.splice_eval_suffix, rippleCellWiring_eval]
    rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [eval, rippleStep, Fin.lastCases_castSucc, Fin.cases_zero]
      rw [GateChain.splice_eval_suffix, rippleCellWiring_eval]
      rfl
    · simp only [eval, rippleStep, Fin.lastCases_castSucc, Fin.cases_succ]
      rw [GateChain.splice_eval_base]
      exact congrFun (rippleLower_eval c input) j.castSucc

theorem rippleStep_gateCount {B : ℕ} (c : BooleanCircuit (B + B + 1) (B + 1)) :
    (rippleStep c).gateCount = c.gateCount + 16 := by
  change ((rippleLower c).chain.splice fullAdder.chain (rippleCellWiring c)).1.gateCount = _
  rw [GateChain.splice_gateCount]
  change (rippleLower c).gateCount + fullAdder.gateCount = _
  rw [rippleLower, compose_gateCount, project_gateCount, fullAdder_gateCount, Nat.zero_add]

theorem rippleAdder_gateCount (B : ℕ) : (rippleAdder B).gateCount = 16 * B := by
  induction B with
  | zero => rfl
  | succ B ih => rw [rippleAdder, rippleStep_gateCount, ih]; omega

theorem rippleTailWiring_left (B : ℕ) (i : Fin B) :
    rippleTailWiring B (rippleLeftWire B i) = rippleLeftWire (B + 1) i.succ := by
  simp only [rippleTailWiring, rippleLeftWire, Fin.lastCases_castSucc, Fin.addCases_left]

theorem rippleTailWiring_right (B : ℕ) (i : Fin B) :
    rippleTailWiring B (rippleRightWire B i) = rippleRightWire (B + 1) i.succ := by
  simp only [rippleTailWiring, rippleRightWire, Fin.lastCases_castSucc, Fin.addCases_right]

theorem rippleTailWiring_carry (B : ℕ) :
    rippleTailWiring B (Fin.last (B + B)) = Fin.last ((B + 1) + (B + 1)) := by
  simp only [rippleTailWiring, Fin.lastCases_last]

/-- Exact addition, including the carry bit beyond the MSB-first output word. -/
theorem rippleAdder_value (B : ℕ) (input : Fin (B + B + 1) → Bool) :
    bitsValue (fun i : Fin B => (rippleAdder B).eval input i.castSucc) +
      2 ^ B * ((rippleAdder B).eval input (Fin.last B)).toNat =
    bitsValue (fun i => input (rippleLeftWire B i)) +
      bitsValue (fun i => input (rippleRightWire B i)) + (input (Fin.last (B + B))).toNat := by
  induction B with
  | zero => simp [bitsValue_zero, rippleAdder, eval_project]
  | succ B ih =>
      let lowInput : Fin (B + B + 1) → Bool := fun i => input (rippleTailWiring B i)
      let low := (rippleAdder B).eval lowInput
      let cellInput := ![input (rippleLeftWire (B + 1) 0),
        input (rippleRightWire (B + 1) 0), low (Fin.last B)]
      have hl := ih lowInput
      change bitsValue (fun i : Fin B => low i.castSucc) + 2 ^ B * (low (Fin.last B)).toNat =
        bitsValue (fun i => input (rippleTailWiring B (rippleLeftWire B i))) +
        bitsValue (fun i => input (rippleTailWiring B (rippleRightWire B i))) +
        (input (rippleTailWiring B (Fin.last (B + B)))).toNat at hl
      simp only [rippleTailWiring_left, rippleTailWiring_right, rippleTailWiring_carry] at hl
      have hc := fullAdder_value cellInput
      have hscaled := congrArg (fun x : ℕ => x * 2 ^ B) hc
      change ((fullAdder.eval cellInput 0).toNat + 2 * (fullAdder.eval cellInput 1).toNat) * 2 ^ B =
        ((input (rippleLeftWire (B + 1) 0)).toNat +
        (input (rippleRightWire (B + 1) 0)).toNat + (low (Fin.last B)).toNat) * 2 ^ B at hscaled
      rw [rippleAdder, rippleStep_eval]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, bitsValue_succ,
        Fin.cases_zero, Fin.cases_succ, pow_succ]
      change (fullAdder.eval cellInput 0).toNat * 2 ^ B +
        bitsValue (fun i : Fin B => low i.castSucc) +
        (2 ^ B * 2) * (fullAdder.eval cellInput 1).toNat = _
      ring_nf at hl hscaled ⊢
      omega

/-- The low output word is the sum reduced modulo its exact word modulus. -/
theorem rippleAdder_mod (B : ℕ) (input : Fin (B + B + 1) → Bool) :
    bitsValue (fun i : Fin B => (rippleAdder B).eval input i.castSucc) =
      (bitsValue (fun i => input (rippleLeftWire B i)) +
        bitsValue (fun i => input (rippleRightWire B i)) +
        (input (Fin.last (B + B))).toNat) % 2 ^ B := by
  have h := congrArg (fun n : ℕ => n % 2 ^ B) (rippleAdder_value B input)
  simpa only [Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (bitsValue_lt_two_pow (fun i : Fin B => (rippleAdder B).eval input i.castSucc))]
    using h

end Autoformalization.ReLUQuadrature.BooleanCircuit
