-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import Autoformalization.ReLUQuadrature.Semantics.MachineRun
import Autoformalization.ReLUQuadrature.Providers.Quadrature

public section
namespace Autoformalization.ReLUQuadrature

theorem quadrature_by_one_count :
    ∃ (C Ctime Csimple : ℕ) (compileCNF runQuadrature runPrescribed : Program),
      0 < C ∧ 0 < Ctime ∧ 0 < Csimple ∧
      ∀ (Φ : Network) (m k : ℕ), k ≤ m →
        (∀ x : ℝ, 0 ≤ x → x < 1 → 0 ≤ Φ.realize x ∧ Φ.realize x < 1) →
        ∃ β : CountingCNF,
          (β.modelCount : ℤ) = ∑ j : Fin (2 ^ m), Φ.gridFloor m k j ∧
          β.numVars ≤ C * Φ.S m ∧
          β.formula.clauses.size ≤ C * Φ.S m ∧
          (∀ clause ∈ β.formula.clauses.toList, clause.size ≤ 3) ∧
          β.encode.length ≤ encodingBound C (Φ.S m) ∧
          |quadrature β m k - Φ.integral| ≤ Φ.D / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ (k + 1) ∧
          (m = k →
            |quadrature β m k - Φ.integral| ≤ (Φ.D + 1 / 2) / (2 : ℝ) ^ k) ∧
          (m = Φ.chosenPrecision k →
            |quadrature β m k - Φ.integral| ≤ 1 / (2 : ℝ) ^ k) ∧
          (m = Φ.chosenPrecision k →
            (Φ.S m : ℝ) ≤ (Csimple : ℝ) * Φ.depth * Φ.maxWidth ^ 2 * (Φ.p : ℕ) *
              (k + Φ.depth * ((Φ.p : ℕ) + Real.logb 2 (Φ.maxWidth + 1)))) ∧
          Φ.R ≤ (Φ.maxWidth + 1) ^ (Φ.depth - 1) ∧
          (∀ oracle : Oracle, ∃ (fuel : ℕ) (s : MachineState),
            machineRun compileCNF oracle fuel (problemEncoding Φ m k) = some s ∧
            s.halted = true ∧ s.outputBits = β.encode ∧ s.queries = [] ∧
            s.elapsed ≤ Ctime * encodingBound C (Φ.S m)) ∧
          (∀ (oracle : Oracle) (Tcount : ℕ → ℕ),
            (∀ γ : CountingCNF, oracle.answer γ.encode = encodeNat γ.modelCount) →
            (∀ (γ : CountingCNF) (h : ℕ), γ.encode.length ≤ h → oracle.cost γ.encode ≤ Tcount h) →
            (∃ (fuel : ℕ) (s : MachineState),
              machineRun runQuadrature oracle fuel (problemEncoding Φ m k) = some s ∧
              s.halted = true ∧ s.outputBits = quadratureEncoding β m k ∧
              s.queries = [β.encode] ∧
              s.elapsed ≤ Ctime * encodingBound C (Φ.S m) + Tcount (encodingBound C (Φ.S m))) ∧
            (m = Φ.chosenPrecision k → ∃ (fuel : ℕ) (s : MachineState),
              machineRun runPrescribed oracle fuel (prescribedProblemEncoding Φ k) = some s ∧
              s.halted = true ∧ s.outputBits = quadratureEncoding β m k ∧
              s.queries = [β.encode] ∧
              s.elapsed ≤ Ctime * encodingBound C (Φ.S m) + Tcount (encodingBound C (Φ.S m)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Autoformalization.ReLUQuadrature.Provider.quadrature_by_one_count
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Autoformalization.ReLUQuadrature
-- FROZEN_ANCHOR_SUFFIX_END
