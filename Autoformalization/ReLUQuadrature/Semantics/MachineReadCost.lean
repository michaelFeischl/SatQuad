module

public import Autoformalization.ReLUQuadrature.Semantics.ReadMachineWord

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Bulk tape/word conversion costs linear time in the transferred bit length.
Malformed input is charged for scanning the available stream before failure. -/
def machineReadCost (stream : List Bool) : ℕ :=
  match readMachineWord stream with
  | some (value, _, used) => used + wordLength value
  | none => stream.length + 1

end Autoformalization.ReLUQuadrature
