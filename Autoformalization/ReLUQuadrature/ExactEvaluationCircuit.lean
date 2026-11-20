module

public import Autoformalization.ReLUQuadrature.NetworkCircuit
public import Autoformalization.ReLUQuadrature.BitSlicing
public import Autoformalization.ReLUQuadrature.OutputExtraction
public import Autoformalization.ReLUQuadrature.ResourceBounds

/-! Exact source grid outputs from the actual network circuit and literal output slice. -/

public section

namespace Autoformalization.ReLUQuadrature.Network
open BooleanCircuit

theorem output_exponent_le_B (Φ : Network) (m : ℕ) :
    m + Φ.depth * Φ.f.val ≤ Φ.B m := by
  have hf : Φ.f.val ≤ (Φ.p : ℕ) + Nat.clog 2 (Φ.maxWidth + 1) := by
    have := Φ.f.isLt
    omega
  have h := Nat.mul_le_mul_left Φ.depth hf
  unfold B
  omega

/-- The output slice is pure wiring of the literal bounded-width integer circuit. -/
@[expose] def evaluationCircuit (Φ : Network) (m k : ℕ) (hk : k ≤ m) : BooleanCircuit m k :=
  (slice (Φ.B m) k (m + Φ.depth * Φ.f.val - k)
    (by have := Φ.output_exponent_le_B m; omega)).compose (Φ.numeratorCircuit m)

theorem evaluationCircuit_gateCount_le (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    (Φ.evaluationCircuit m k hk).gateCount ≤ 257 * Φ.S m := by
  rw [evaluationCircuit, compose_gateCount, slice_gateCount, Nat.add_zero]
  exact Φ.numeratorCircuit_gateCount_le m

theorem evaluationCircuit_gridFloor (Φ : Network)
    (hΦ : ∀ x ∈ Set.Ico (0 : ℝ) 1, Φ.realize x ∈ Set.Ico (0 : ℝ) 1)
    (m k : ℕ) (hk : k ≤ m) (j : Fin (2 ^ m)) :
    (bitsValue ((Φ.evaluationCircuit m k hk).eval ((bitsEquivFin m).symm j)) : ℤ) =
      Φ.gridFloor m k j := by
  have hn := Φ.gridNumerator_nonneg hΦ m j
  have hb : Φ.gridNumerator m j < (2 : ℤ) ^ Φ.B m :=
    (Φ.gridNumerator_lt hΦ m j).trans_le
      (pow_le_pow_right₀ (by norm_num) (Φ.output_exponent_le_B m))
  have hg := Φ.gridFloor_lt hΦ m k j
  have he := Φ.gridFloor_eq_div_gridNumerator m k hk j
  have hd : ((Φ.gridNumerator m j).toNat /
      2 ^ (m + Φ.depth * Φ.f.val - k) : ℕ) < 2 ^ k := by
    have hz : (((Φ.gridNumerator m j).toNat /
        2 ^ (m + Φ.depth * Φ.f.val - k) : ℕ) : ℤ) = Φ.gridFloor m k j := by
      rw [Int.natCast_ediv, Int.toNat_of_nonneg hn, Nat.cast_pow, Nat.cast_ofNat, ← he]
    exact_mod_cast (hz ▸ hg)
  rw [evaluationCircuit, eval_compose, bitsValue_eval_slice, eval_numeratorCircuit_encode,
    bitsValue_signedBits_of_nonneg_lt _ _ hn hb, Nat.mod_eq_of_lt hd,
    Int.natCast_ediv, Int.toNat_of_nonneg hn, Nat.cast_pow, Nat.cast_ofNat, ← he]

/-- Complete mathematical grid-circuit correctness; machine generation is a separate obligation. -/
theorem evaluationCircuit_correct (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (hΦ : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 ≤ Φ.realize x ∧ Φ.realize x < 1)
    (input : Fin m → Bool) :
    (bitsValue ((Φ.evaluationCircuit m k hk).eval input) : ℤ) =
      ⌊(2 : ℝ) ^ k * Φ.realize ((bitsValue input : ℝ) / (2 : ℝ) ^ m)⌋ := by
  have h := Φ.evaluationCircuit_gridFloor (fun x hx => hΦ x hx.1 hx.2)
    m k hk ((bitsEquivFin m) input)
  simpa only [Equiv.symm_apply_apply, gridFloor, gridValue, bitsEquivFin_val] using h

end Autoformalization.ReLUQuadrature.Network
