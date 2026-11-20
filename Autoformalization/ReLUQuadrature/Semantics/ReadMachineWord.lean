module

public import Autoformalization.ReLUQuadrature.Semantics.MachineWordCode

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Parse exactly one canonical word, returning its value, remaining stream,
and consumed length. Truncation and noncanonical high zero bits fail. -/
def readMachineWord (stream : List Bool) : Option (ℕ × List Bool × ℕ) := do
  let width := (stream.takeWhile id).length
  let false :: rest := stream.dropWhile id | none
  let payload := rest.take width
  if payload.length ≠ width then none else do
    let value := payload.foldr (fun bit acc => 2 * acc + if bit then 1 else 0) 0
    if value.bits ≠ payload then none else
      some (value, rest.drop width, 2 * width + 1)

end Autoformalization.ReLUQuadrature
