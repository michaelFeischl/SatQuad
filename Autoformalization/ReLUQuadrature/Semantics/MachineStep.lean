module

public import Autoformalization.ReLUQuadrature.Semantics.MachineStateWrite

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- One deterministic instruction. Invalid instruction addresses and stepping a
halted state fail. Reading an exhausted input/answer stream takes an explicit
EOF branch. `sub` is natural subtraction, and writes emit the low bit. -/
def machineStep (program : Program) (oracle : Oracle)
    (s : MachineState) : Option MachineState := do
  if s.halted then none else do
    let i ← program[s.pc]?
    let next := { s with pc := s.pc + 1, elapsed := s.elapsed + instructionCost oracle i s }
    match i with
    | .literal d v => some (next.write d v)
    | .copy d a => some (next.write d (s.memory a))
    | .add d a b => some (next.write d (s.memory a + s.memory b))
    | .sub d a b => some (next.write d (s.memory a - s.memory b))
    | .bitAnd d a b => some (next.write d (Nat.land (s.memory a) (s.memory b)))
    | .bitOr d a b => some (next.write d (Nat.lor (s.memory a) (s.memory b)))
    | .bitXor d a b => some (next.write d (Nat.xor (s.memory a) (s.memory b)))
    | .shiftLeft d a => some (next.write d (2 * s.memory a))
    | .shiftRight d a => some (next.write d (s.memory a / 2))
    | .load d a => some (next.write d (s.memory (s.memory a)))
    | .store a b => some (next.write (s.memory a) (s.memory b))
    | .jump target => some { next with pc := target }
    | .branchZero a target =>
        some { next with pc := if s.memory a = 0 then target else s.pc + 1 }
    | .readInput d target =>
        match s.input with
        | [] => some { next with pc := target }
        | b :: bs => some { next.write d (if b then 1 else 0) with input := bs }
    | .readAnswer d target =>
        match s.answer with
        | [] => some { next with pc := target }
        | b :: bs => some { next.write d (if b then 1 else 0) with answer := bs }
    | .writeOutput a => some { next with outputRev := (s.memory a % 2 == 1) :: s.outputRev }
    | .writeQuery a => some { next with queryRev := (s.memory a % 2 == 1) :: s.queryRev }
    | .readNatInput d => do
        let (value, rest, _) ← readMachineWord s.input
        some { next.write d value with input := rest }
    | .readNatAnswer d => do
        let (value, rest, _) ← readMachineWord s.answer
        some { next.write d value with answer := rest }
    | .writeNatOutput a =>
        some { next with outputRev := (machineWordCode (s.memory a)).reverse ++ s.outputRev }
    | .writeNatQuery a =>
        some { next with queryRev := (machineWordCode (s.memory a)).reverse ++ s.queryRev }
    | .clearQuery => some { next with queryRev := [] }
    | .callOracle => some { next with
        answer := oracle.answer s.queryRev.reverse
        queriesRev := s.queryRev.reverse :: s.queriesRev }
    | .halt => some { next with halted := true }

end Autoformalization.ReLUQuadrature
