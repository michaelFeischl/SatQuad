module

public import Autoformalization.ReLUQuadrature.CircuitComposition

/-!
# Literal Boolean arithmetic cells

Primary inputs are a, b, and (for the full adder) carry-in. Two-output cells
return sum at index 0 and carry-out at index 1. These are bit-cell ports;
they do not change the frozen convention that word vectors are MSB-first.
-/

public section

namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- OR using only four literal AND/NOT gates. -/
@[expose] def orGate : BooleanCircuit 2 1 where
  wires := 6
  chain :=
    GateChain.inputs
      |>.append (.not 0)
      |>.append (.not 1)
      |>.append (.and 2 3)
      |>.append (.not 4)
  outputs := ![5]

/-- XOR using seven literal AND/NOT gates. -/
@[expose] def xorGate : BooleanCircuit 2 1 where
  wires := 9
  chain :=
    GateChain.inputs
      |>.append (.and 0 1)
      |>.append (.not 0)
      |>.append (.not 1)
      |>.append (.and 3 4)
      |>.append (.not 5)
      |>.append (.not 2)
      |>.append (.and 6 7)
  outputs := ![8]

/-- Half adder: output 0 is sum, output 1 is carry. -/
@[expose] def halfAdder : BooleanCircuit 2 2 where
  wires := 9
  chain :=
    GateChain.inputs
      |>.append (.and 0 1)
      |>.append (.not 0)
      |>.append (.not 1)
      |>.append (.and 3 4)
      |>.append (.not 5)
      |>.append (.not 2)
      |>.append (.and 6 7)
  outputs := ![8, 2]

/-- Full adder: inputs 0,1,2 are a,b,carry-in; outputs are sum,carry-out. -/
@[expose] def fullAdder : BooleanCircuit 3 2 where
  wires := 19
  chain :=
    GateChain.inputs
      |>.append (.and 0 1)
      |>.append (.not 0)
      |>.append (.not 1)
      |>.append (.and 4 5)
      |>.append (.not 6)
      |>.append (.not 3)
      |>.append (.and 7 8)
      |>.append (.and 9 2)
      |>.append (.not 9)
      |>.append (.not 2)
      |>.append (.and 11 12)
      |>.append (.not 13)
      |>.append (.not 10)
      |>.append (.and 14 15)
      |>.append (.and 8 15)
      |>.append (.not 17)
  outputs := ![16, 18]

theorem orGate_gateCount : orGate.gateCount = 4 := rfl

theorem xorGate_gateCount : xorGate.gateCount = 7 := rfl

theorem halfAdder_gateCount : halfAdder.gateCount = 7 := rfl

theorem fullAdder_gateCount : fullAdder.gateCount = 16 := rfl

theorem eval_orGate : ∀ (input : Fin 2 → Bool),
    orGate.eval input = ![input 0 || input 1] := by decide

theorem eval_xorGate : ∀ (input : Fin 2 → Bool),
    xorGate.eval input = ![xor (input 0) (input 1)] := by decide

theorem eval_halfAdder : ∀ (input : Fin 2 → Bool),
    halfAdder.eval input = ![xor (input 0) (input 1), input 0 && input 1] := by decide

theorem eval_fullAdder : ∀ (input : Fin 3 → Bool),
    fullAdder.eval input = ![xor (xor (input 0) (input 1)) (input 2),
      (input 0 && input 1) || (xor (input 0) (input 1) && input 2)] := by decide +kernel

/-- The sum and carry ports encode the exact natural sum of the two input bits. -/
theorem halfAdder_value (input : Fin 2 → Bool) :
    (halfAdder.eval input 0).toNat + 2 * (halfAdder.eval input 1).toNat =
      (input 0).toNat + (input 1).toNat := by
  rw [eval_halfAdder]
  cases input 0 <;> cases input 1 <;> simp

/-- The full adder preserves the exact input sum, including carry-in. -/
theorem fullAdder_value (input : Fin 3 → Bool) :
    (fullAdder.eval input 0).toNat + 2 * (fullAdder.eval input 1).toNat =
      (input 0).toNat + (input 1).toNat + (input 2).toNat := by
  rw [eval_fullAdder]
  cases input 0 <;> cases input 1 <;> cases input 2 <;> simp

end Autoformalization.ReLUQuadrature.BooleanCircuit
