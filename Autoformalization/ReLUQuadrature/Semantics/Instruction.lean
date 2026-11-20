module

public import Autoformalization.ReLUQuadrature.Semantics.MachineReadCost

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Finite instruction syntax; operands are literal register indices unless noted. -/
inductive Instruction where
  | literal (dst value : ℕ)
  | copy (dst src : ℕ)
  | add (dst left right : ℕ)
  | sub (dst left right : ℕ)
  | bitAnd (dst left right : ℕ)
  | bitOr (dst left right : ℕ)
  | bitXor (dst left right : ℕ)
  | shiftLeft (dst src : ℕ)
  | shiftRight (dst src : ℕ)
  | load (dst pointer : ℕ)
  | store (pointer src : ℕ)
  | jump (target : ℕ)
  | branchZero (src target : ℕ)
  | readInput (dst eofTarget : ℕ)
  | readAnswer (dst eofTarget : ℕ)
  | writeOutput (src : ℕ)
  | writeQuery (src : ℕ)
  | readNatInput (dst : ℕ)
  | readNatAnswer (dst : ℕ)
  | writeNatOutput (src : ℕ)
  | writeNatQuery (src : ℕ)
  | clearQuery
  | callOracle
  | halt
  deriving DecidableEq

end Autoformalization.ReLUQuadrature
