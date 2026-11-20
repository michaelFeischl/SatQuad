module

public import Autoformalization.ReLUQuadrature.MachineCircuitCompiler
public import Autoformalization.ReLUQuadrature.ExactEvaluationCircuit

/-! Uniform original-byte construction of the same exact source grid circuit. -/

public section
namespace Autoformalization.ReLUQuadrature.Provider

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
            s.halted = true ∧ s.outputBits = c.encode ∧ s.queries = [])  := by
  refine ⟨257,circuitCompilerProgram,by decide,?_⟩
  intro Φ m k hk hΦ
  refine ⟨Φ.evaluationCircuit m k hk,Φ.evaluationCircuit_gateCount_le m k hk,
    Φ.evaluationCircuit_correct m k hk hΦ,?_⟩
  intro oracle
  obtain ⟨fuel,s,hfuel,hrun,halt,output,history,cost⟩ := machineRun_circuitCompiler oracle Φ m k hk
  exact ⟨fuel,s,hrun,halt,output,history⟩

end Autoformalization.ReLUQuadrature.Provider
