-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import Autoformalization.ReLUQuadrature.Semantics.MachineRun
import Autoformalization.ReLUQuadrature.Providers.ExactCircuit

public section
namespace Autoformalization.ReLUQuadrature

theorem exact_grid_circuit :
    ∃ (C : ℕ) (compileCircuit : Program),
      0 < C ∧
      ∀ (Φ : Network) (m k : ℕ), k ≤ m →
        (∀ x : ℝ, 0 ≤ x → x < 1 → 0 ≤ Φ.realize x ∧ Φ.realize x < 1) →
        ∃ c : BooleanCircuit m k,
          c.gateCount ≤ C * Φ.S m ∧
          (∀ input : Fin m → Bool,
            (bitsValue (c.eval input) : ℤ) =
              ⌊(2 : ℝ) ^ k * Φ.realize ((bitsValue input : ℝ) / (2 : ℝ) ^ m)⌋) ∧
          (∀ oracle : Oracle, ∃ (fuel : ℕ) (s : MachineState),
            machineRun compileCircuit oracle fuel (problemEncoding Φ m k) = some s ∧
            s.halted = true ∧ s.outputBits = c.encode ∧ s.queries = []) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Autoformalization.ReLUQuadrature.Provider.exact_grid_circuit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Autoformalization.ReLUQuadrature
-- FROZEN_ANCHOR_SUFFIX_END
