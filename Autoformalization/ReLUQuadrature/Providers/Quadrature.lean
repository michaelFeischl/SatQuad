module

public import Autoformalization.ReLUQuadrature.MachineQuadratureCompiler
public import Autoformalization.ReLUQuadrature.MathematicalConstruction
public import Autoformalization.ReLUQuadrature.RuntimeBudget

/-! The same source formula, actual uniform programs and shared encoding constant close Theorem1. -/

public section
namespace Autoformalization.ReLUQuadrature.Provider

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
              s.elapsed ≤ Ctime * encodingBound C (Φ.S m) + Tcount (encodingBound C (Φ.S m))))  := by
  obtain ⟨C,hC,hmath⟩ := Network.quadratureCNF_mathematical_properties
  obtain ⟨T,hT,hwork⟩ := exists_linear_word_time_bound 100000000 1024 C hC
  refine ⟨C,T+2,6,quadratureCNFCompilerProgram,quadratureCompilerProgram,
    prescribedQuadratureCompilerProgram,hC,by omega,by decide,?_⟩
  intro Φ m k hk hΦ
  let β := Φ.quadratureCNF m k hk
  obtain ⟨hcount,hvars,hclauses,hwidth,hlen,herror,hdiagonal,hprescribed,hsimple,hR⟩ :=
    hmath Φ m k hk hΦ
  have hraw : 100000000*Φ.S m*wordLength (1024*Φ.S m)+2*β.encode.length ≤
      (T+2)*encodingBound C (Φ.S m) :=
    runtime_with_encoded_output_le _ _ _ _ (hwork (Φ.S m) (Φ.S_pos m)) hlen
  refine ⟨β,hcount,hvars,hclauses,hwidth,hlen,herror,hdiagonal,hprescribed,?_,hR,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using hsimple
  · intro oracle
    obtain ⟨fuel,s,hfuel,hrun,hpc,halt,output,history,cost⟩ :=
      machineRun_quadratureCNFCompiler oracle Φ m k hk
    exact ⟨fuel,s,hrun,halt,output,history,cost.trans hraw⟩
  · intro oracle Tcount hanswer hcost
    have hqueryCost := hcost β (encodingBound C (Φ.S m)) hlen
    constructor
    · obtain ⟨fuel,s,hfuel,hrun,hpc,halt,output,history,cost⟩ :=
        machineRun_quadratureCompiler oracle Φ m k hk hanswer
      refine ⟨fuel,s,hrun,halt,output,history,?_⟩
      exact cost.trans (Nat.add_le_add hraw hqueryCost)
    · intro hm
      subst m
      obtain ⟨fuel,s,hfuel,hrun,hpc,halt,output,history,cost⟩ :=
        machineRun_prescribedQuadratureCompiler oracle Φ k hanswer
      refine ⟨fuel,s,hrun,halt,output,history,?_⟩
      exact cost.trans (Nat.add_le_add hraw hqueryCost)

end Autoformalization.ReLUQuadrature.Provider
