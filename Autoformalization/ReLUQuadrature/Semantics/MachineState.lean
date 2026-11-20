module

public import Autoformalization.ReLUQuadrature.Semantics.Oracle

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Memory has an unbounded natural address space and natural-valued cells.
Buffers use reversed lists so that writing a bit is a constant-time append.
The query log is observational history, not program-accessible storage. -/
structure MachineState where
  pc : ℕ
  memory : ℕ → ℕ
  input : List Bool
  answer : List Bool
  outputRev : List Bool
  queryRev : List Bool
  queriesRev : List (List Bool)
  elapsed : ℕ
  halted : Bool

end Autoformalization.ReLUQuadrature
