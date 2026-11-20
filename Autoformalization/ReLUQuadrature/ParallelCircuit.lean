module

public import Autoformalization.ReLUQuadrature.CircuitComposition

/-! Two circuits sharing the same primary inputs with disjoint auxiliary wires. -/

public section

namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- Compute both output blocks while declaring the primary input block only once. -/
@[expose] def parallel {m k l : ℕ} (left : BooleanCircuit m k) (right : BooleanCircuit m l) :
    BooleanCircuit m (k + l) where
  wires := left.wires + right.chain.gateCount
  chain := (left.chain.splice right.chain left.chain.inputWire).1
  outputs := Fin.addCases
    (fun i => (left.outputs i).castAdd right.chain.gateCount)
    (fun j => (left.chain.splice right.chain left.chain.inputWire).2 (right.outputs j))

theorem eval_parallel_left {m k l : ℕ} (left : BooleanCircuit m k)
    (right : BooleanCircuit m l) (input : Fin m → Bool) (i : Fin k) :
    (left.parallel right).eval input (i.castAdd l) = left.eval input i := by
  simp only [eval, parallel, Fin.addCases_left]
  exact GateChain.splice_eval_base left.chain right.chain left.chain.inputWire input (left.outputs i)

theorem eval_parallel_right {m k l : ℕ} (left : BooleanCircuit m k)
    (right : BooleanCircuit m l) (input : Fin m → Bool) (j : Fin l) :
    (left.parallel right).eval input (j.natAdd k) = right.eval input j := by
  simp only [eval, parallel, Fin.addCases_right]
  rw [GateChain.splice_eval_suffix]
  congr 1
  funext i
  exact left.chain.eval_inputWire input i

theorem parallel_gateCount {m k l : ℕ} (left : BooleanCircuit m k)
    (right : BooleanCircuit m l) :
    (left.parallel right).gateCount = left.gateCount + right.gateCount :=
  GateChain.splice_gateCount left.chain right.chain left.chain.inputWire

end Autoformalization.ReLUQuadrature.BooleanCircuit
