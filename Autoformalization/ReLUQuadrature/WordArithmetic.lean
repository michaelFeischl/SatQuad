module

public import Autoformalization.ReLUQuadrature.RippleAdder
public import Autoformalization.ReLUQuadrature.SignedWords

/-! Whole-word modular and exact signed addition from the literal ripple circuit. -/

public section

namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- Supply a literal false carry after the two primary word blocks. -/
@[expose] def appendFalseCarry (B : ℕ) : BooleanCircuit (B + B) (B + B + 1) where
  wires := B + B + 1
  chain := GateChain.inputs.append (.fixed false)
  outputs := id

theorem eval_appendFalseCarry (B : ℕ) (input : Fin (B + B) → Bool) :
    (appendFalseCarry B).eval input = Fin.lastCases false input := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [eval, appendFalseCarry, id_eq, Fin.lastCases_last]
    exact GateChain.eval_append_last .inputs (.fixed false) input
  · simp only [eval, appendFalseCarry, id_eq, Fin.lastCases_castSucc]
    exact GateChain.eval_append_castSucc .inputs (.fixed false) input j

/-- Add two B-bit words and discard the final carry, preserving all low word bits. -/
@[expose] def addWords (B : ℕ) : BooleanCircuit (B + B) B :=
  (project (fun i : Fin B => i.castSucc)).compose
    ((rippleAdder B).compose (appendFalseCarry B))

theorem addWords_gateCount (B : ℕ) : (addWords B).gateCount = 16 * B + 1 := by
  simp only [addWords, compose_gateCount, project_gateCount, rippleAdder_gateCount, Nat.add_zero]
  change 1 + 16 * B = 16 * B + 1
  omega

theorem addWords_value (B : ℕ) (input : Fin (B + B) → Bool) :
    bitsValue ((addWords B).eval input) =
      (bitsValue (fun i : Fin B => input (i.castAdd B)) +
        bitsValue (fun i : Fin B => input (i.natAdd B))) % 2 ^ B := by
  simp only [addWords, eval_compose]
  change bitsValue (fun i : Fin B =>
    (rippleAdder B).eval ((appendFalseCarry B).eval input) i.castSucc) = _
  rw [rippleAdder_mod, eval_appendFalseCarry]
  simp only [rippleLeftWire, rippleRightWire, Fin.lastCases_castSucc,
    Fin.lastCases_last, Bool.toNat_false, Nat.add_zero]

theorem wordToBitVec_addWords (B : ℕ) (left right : Fin B → Bool) :
    wordToBitVec ((addWords B).eval (Fin.append left right)) =
      wordToBitVec left + wordToBitVec right := by
  apply BitVec.eq_of_toNat_eq
  rw [wordToBitVec_toNat, addWords_value, BitVec.toNat_add,
    wordToBitVec_toNat, wordToBitVec_toNat]
  simp only [Fin.append_left, Fin.append_right]

/-- Representable signed sums are exact; the network partial-sum bounds supply this condition. -/
theorem signedValue_addWords (B : ℕ) (hB : 0 < B) (left right : Fin B → Bool)
    (hlo : -(2 : ℤ) ^ (B - 1) ≤ signedValue left + signedValue right)
    (hhi : signedValue left + signedValue right < (2 : ℤ) ^ (B - 1)) :
    signedValue ((addWords B).eval (Fin.append left right)) =
      signedValue left + signedValue right := by
  rw [signedValue, wordToBitVec_addWords, BitVec.toInt_add]
  change (signedValue left + signedValue right).bmod (2 ^ B) = _
  rw [← BitVec.toInt_ofInt]
  exact BitVec.toInt_ofInt_eq_self hB hlo hhi

end Autoformalization.ReLUQuadrature.BooleanCircuit
