module

public import Autoformalization.ReLUQuadrature.Semantics.BooleanCircuitGateCount

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def BooleanCircuit.encode {m k : ℕ} (c : BooleanCircuit m k) : List Bool :=
  encodeNat m ++ encodeNat k ++ encodeNat c.gateCount ++ c.chain.encode ++
    encodeList (fun i : Fin c.wires => encodeNat i.val) (List.ofFn c.outputs)

end Autoformalization.ReLUQuadrature
