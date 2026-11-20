module

public import Autoformalization.ReLUQuadrature.Semantics.InstructionImmediates

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Linear word-operation costs plus logarithmic instruction/register addressing.
Shifts move only one bit. There is no unit-cost multiplication or arbitrary
function evaluation. Oracle calls also pay to transmit the query and answer. -/
def instructionCost (oracle : Oracle) (i : Instruction) (s : MachineState) : ℕ :=
  1 + wordLength s.pc + wordLength (s.pc + 1) +
    (i.immediates.map wordLength).sum +
    match i with
    | .literal _ v => wordLength v
    | .copy _ a | .shiftLeft _ a | .shiftRight _ a
    | .branchZero a _ | .writeOutput a | .writeQuery a => wordLength (s.memory a) + 1
    | .add _ a b | .sub _ a b | .bitAnd _ a b | .bitOr _ a b
    | .bitXor _ a b => wordLength (s.memory a) + wordLength (s.memory b) + 1
    | .load _ a => wordLength (s.memory a) + wordLength (s.memory (s.memory a))
    | .store a b => wordLength (s.memory a) + wordLength (s.memory b)
    | .readNatInput _ => machineReadCost s.input
    | .readNatAnswer _ => machineReadCost s.answer
    | .writeNatOutput a | .writeNatQuery a =>
        (machineWordCode (s.memory a)).length + wordLength (s.memory a)
    | .callOracle => 2 * s.queryRev.length +
        (oracle.answer s.queryRev.reverse).length + oracle.cost s.queryRev.reverse
    | .halt => s.outputRev.length
    | .jump _ | .readInput _ _ | .readAnswer _ _ | .clearQuery => 1

end Autoformalization.ReLUQuadrature
