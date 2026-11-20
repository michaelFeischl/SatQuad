module

public import Autoformalization.ReLUQuadrature.ExactEvaluationCircuit
public import Autoformalization.ReLUQuadrature.CountingSize
public import Autoformalization.ReLUQuadrature.QuadratureError
public import Autoformalization.ReLUQuadrature.SizeBounds

/-! The same concrete formula has the source count, size, encoding and analytic properties.
Uniform machine programs and their cost bounds remain separate proof obligations. -/

public section

namespace Autoformalization.ReLUQuadrature.Network

/-- The concrete full-equivalence threshold encoding of the actual grid evaluator. -/
@[expose] def quadratureCNF (Φ : Network) (m k : ℕ) (hk : k ≤ m) : CountingCNF :=
  (Φ.evaluationCircuit m k hk).countingCNF

theorem quadratureCNF_count (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (hΦ : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 ≤ Φ.realize x ∧ Φ.realize x < 1) :
    ((Φ.quadratureCNF m k hk).modelCount : ℤ) = ∑ j : Fin (2 ^ m), Φ.gridFloor m k j :=
  (Φ.evaluationCircuit m k hk).countingCNF_count_of_grid_correct Φ m k
    (Φ.evaluationCircuit_correct m k hk hΦ)

/-- All non-operational conclusions use one explicit formula and one uniform size constant. -/
theorem quadratureCNF_mathematical_properties :
    ∃ C : ℕ, 0 < C ∧ ∀ (Φ : Network) (m k : ℕ) (hk : k ≤ m),
      (∀ x : ℝ, 0 ≤ x → x < 1 → 0 ≤ Φ.realize x ∧ Φ.realize x < 1) →
      let β := Φ.quadratureCNF m k hk
      (β.modelCount : ℤ) = ∑ j : Fin (2 ^ m), Φ.gridFloor m k j ∧
      β.numVars ≤ C * Φ.S m ∧
      β.formula.clauses.size ≤ C * Φ.S m ∧
      (∀ clause ∈ β.formula.clauses.toList, clause.size ≤ 3) ∧
      β.encode.length ≤ encodingBound C (Φ.S m) ∧
      |quadrature β m k - Φ.integral| ≤ Φ.D / (2 : ℝ)^m + 1 / (2 : ℝ)^(k+1) ∧
      (m = k → |quadrature β m k - Φ.integral| ≤ (Φ.D+1/2)/(2 : ℝ)^k) ∧
      (m = Φ.chosenPrecision k → |quadrature β m k - Φ.integral| ≤ 1/(2 : ℝ)^k) ∧
      (m = Φ.chosenPrecision k → (Φ.S m : ℝ) ≤
        6 * Φ.depth * Φ.maxWidth^2 * (Φ.p : ℕ) *
          (k + Φ.depth * ((Φ.p : ℕ) + Real.logb 2 (Φ.maxWidth+1)))) ∧
      Φ.R ≤ (Φ.maxWidth+1)^(Φ.depth-1) := by
  obtain ⟨C, hC, hsize⟩ := BooleanCircuit.exists_countingCNF_size_constant 257
  refine ⟨C, hC, ?_⟩
  intro Φ m k hk hΦ
  let β := Φ.quadratureCNF m k hk
  have hc := Φ.quadratureCNF_count m k hk hΦ
  have hs := hsize Φ m k hk (Φ.evaluationCircuit m k hk)
    (Φ.evaluationCircuit_gateCount_le m k hk)
  have hr : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1 :=
    fun x hx => hΦ x hx.1 hx.2
  refine ⟨hc, hs.1, hs.2.1, (Φ.evaluationCircuit m k hk).countingCNF_clause_size_le,
    hs.2.2, Φ.quadrature_error_of_count β m k hr hc, ?_, ?_, ?_, Φ.R_le_maxWidth_pow⟩
  · intro hm
    change |quadrature β m k - Φ.integral| ≤ (Φ.D + 1 / 2) / (2 : ℝ)^k
    have he := Φ.quadrature_error_of_count β m k hr hc
    rw [hm, Φ.error_expression_eq_same_precision] at he
    simpa only [hm] using he
  · intro hm
    change |quadrature β m k - Φ.integral| ≤ 1 / (2 : ℝ)^k
    have he := Φ.quadrature_error_of_count β m k hr hc
    rw [hm] at he
    simpa only [hm] using he.trans (Φ.error_expression_le_chosenPrecision k)
  · intro hm
    simpa only [hm] using Φ.S_chosenPrecision_le k

end Autoformalization.ReLUQuadrature.Network
