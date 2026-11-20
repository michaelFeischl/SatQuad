module

public import Autoformalization.ReLUQuadrature.CountingReduction
public import Autoformalization.ReLUQuadrature.ResourceBounds
public import Autoformalization.ReLUQuadrature.EncodingBound

import Mathlib.Tactic.Ring

/-! Uniform size and actual encoding bounds for the concrete threshold CNF. -/

public section

namespace Autoformalization.ReLUQuadrature.BooleanCircuit

theorem countingCNF_numVars_le (Φ : Network) (m k A : ℕ) (hk : k ≤ m)
    (c : BooleanCircuit m k) (hc : c.gateCount ≤ A * Φ.S m) :
    c.countingCNF.numVars ≤ (A + 19) * Φ.S m := by
  have hi := Φ.input_widths_le_two_S m k hk
  have hkm := hk.trans (Φ.m_le_S m)
  have h17 := Nat.mul_le_mul_left 17 hkm
  rw [countingCNF_numVars, Nat.add_mul]
  omega

theorem countingCNF_numClauses_linear (Φ : Network) (m k A : ℕ) (hk : k ≤ m)
    (c : BooleanCircuit m k) (hc : c.gateCount ≤ A * Φ.S m) :
    c.countingCNF.formula.clauses.size ≤ (3 * A + 55) * Φ.S m := by
  have hkm := hk.trans (Φ.m_le_S m)
  have h17 := Nat.mul_le_mul_left 17 hkm
  have hs := Φ.S_pos m
  calc
    _ ≤ 3 * (c.gateCount + (17 * k + 1)) + 1 := c.countingCNF_numClauses_le
    _ ≤ 3 * (A * Φ.S m + (17 * Φ.S m + 1)) + 1 := by omega
    _ ≤ (3 * A + 55) * Φ.S m := by rw [Nat.add_mul, Nat.mul_assoc]; omega

/-- Enlarge one absolute constant once, before the network and precision are supplied. -/
theorem exists_countingCNF_size_constant (A : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (Φ : Network) (m k : ℕ), k ≤ m →
      ∀ c : BooleanCircuit m k, c.gateCount ≤ A * Φ.S m →
        c.countingCNF.numVars ≤ C * Φ.S m ∧
        c.countingCNF.formula.clauses.size ≤ C * Φ.S m ∧
        c.countingCNF.encode.length ≤ encodingBound C (Φ.S m) := by
  let D := 3 * A + 55
  obtain ⟨C, hDC, hC, henc⟩ := exists_encoding_constant (2 * D + 1) (by omega)
  refine ⟨C, hC, ?_⟩
  intro Φ m k hk c hc
  have hv : c.countingCNF.numVars ≤ D * Φ.S m := by
    exact (countingCNF_numVars_le Φ m k A hk c hc).trans
      (Nat.mul_le_mul_right _ (by dsimp [D]; omega))
  have hq : c.countingCNF.formula.clauses.size ≤ D * Φ.S m :=
    countingCNF_numClauses_linear Φ m k A hk c hc
  have hDC' : D ≤ C := by omega
  refine ⟨hv.trans (Nat.mul_le_mul_right _ hDC'),
    hq.trans (Nat.mul_le_mul_right _ hDC'), ?_⟩
  apply henc (Φ.S m) c.countingCNF (Φ.S_pos m)
  · have hs := Φ.S_pos m
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  · exact c.countingCNF_clause_size_le

end Autoformalization.ReLUQuadrature.BooleanCircuit
