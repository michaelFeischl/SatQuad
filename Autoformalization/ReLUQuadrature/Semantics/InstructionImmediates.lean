module

public import Autoformalization.ReLUQuadrature.Semantics.InitialState

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Every immediate field is read at its binary length, including jump targets. -/
def Instruction.immediates : Instruction → List ℕ
  | .literal d v => [d, v]
  | .copy d a | .shiftLeft d a | .shiftRight d a | .load d a
  | .store d a | .branchZero d a | .readInput d a | .readAnswer d a => [d, a]
  | .add d a b | .sub d a b | .bitAnd d a b | .bitOr d a b
  | .bitXor d a b => [d, a, b]
  | .jump a | .writeOutput a | .writeQuery a | .readNatInput a
  | .readNatAnswer a | .writeNatOutput a | .writeNatQuery a => [a]
  | .clearQuery | .callOracle | .halt => []

end Autoformalization.ReLUQuadrature
