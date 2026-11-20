module

public import Autoformalization.ReLUQuadrature.CircuitComposition

/-! Arbitrarily many specified constant output bits from two shared fixed gates. -/

public section

namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- Both Boolean constants are explicitly declared gates; all output references share them. -/
@[expose] def constBits (m k : ℕ) (value : Fin k → Bool) : BooleanCircuit m k where
  wires := m + 2
  chain := GateChain.inputs |>.append (.fixed false) |>.append (.fixed true)
  outputs := fun i => if value i then Fin.last (m + 1) else (Fin.last m).castSucc

theorem eval_constBits (m k : ℕ) (value : Fin k → Bool) (input : Fin m → Bool) :
    (constBits m k value).eval input = value := by
  funext i
  cases h : value i
  · simp only [eval, constBits, h, Bool.false_eq_true, ↓reduceIte]
    rw [GateChain.eval_append_castSucc, GateChain.eval_append_last]
    rfl
  · simp only [eval, constBits, h, ↓reduceIte]
    rw [GateChain.eval_append_last]
    rfl

theorem constBits_gateCount (m k : ℕ) (value : Fin k → Bool) :
    (constBits m k value).gateCount = 2 := rfl

end Autoformalization.ReLUQuadrature.BooleanCircuit
