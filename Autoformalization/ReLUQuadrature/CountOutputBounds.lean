module

public import Autoformalization.ReLUQuadrature.CountingReduction
public import Autoformalization.ReLUQuadrature.ResourceBounds
public import Autoformalization.ReLUQuadrature.BinaryEncoding
public import Autoformalization.ReLUQuadrature.Semantics.QuadratureEncoding

import Mathlib.Data.Nat.Size

/-! Actual count and answer-bit bounds, independent of the number of auxiliary circuit wires. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace BooleanCircuit

/-- Unique gate extension bounds the count by the number of primary inputs. -/
theorem acceptingCNF_modelCount_le {m : ℕ} (c : BooleanCircuit m 1) :
    c.acceptingCNF.modelCount ≤ 2^m := by
  rw [acceptingCNF_modelCount]
  have h := Finset.card_filter_le (s := Finset.univ) (p := fun input : Fin m → Bool => c.eval input 0=true)
  simpa using h

theorem countingCNF_modelCount_le {m k : ℕ} (c : BooleanCircuit m k) :
    c.countingCNF.modelCount ≤ 2^(m+k) := c.thresholdCircuit.acceptingCNF_modelCount_le

/-- Even a maximal count has only one more bit than its primary-input width. -/
theorem countingCNF_count_bits_length_le {m k : ℕ} (c : BooleanCircuit m k) :
    c.countingCNF.modelCount.bits.length ≤ m+k+1 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have h := c.countingCNF_modelCount_le
  have hp : 0 < 2^(m+k) := pow_pos (by decide) _
  rw [pow_succ]
  omega

theorem countingCNF_answer_length_le {m k : ℕ} (c : BooleanCircuit m k) :
    (encodeNat c.countingCNF.modelCount).length ≤ 2*(m+k+1)+1 := by
  rw [encodeNat_length]
  have h := c.countingCNF_count_bits_length_le
  omega

theorem countingCNF_numerator_bits_length_le {m k : ℕ} (c : BooleanCircuit m k) :
    (2*c.countingCNF.modelCount+2^m).bits.length ≤ m+k+2 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have hc := c.countingCNF_modelCount_le
  have hm : 2^m ≤ 2^(m+k) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right m k)
  have hp : 0 < 2^(m+k) := pow_pos (by decide) _
  rw [pow_add]
  norm_num
  omega

theorem countingCNF_quadratureEncoding_length_le {m k : ℕ} (c : BooleanCircuit m k) :
    (quadratureEncoding c.countingCNF m k).length ≤ 4*(m+k+2)+2 := by
  have hn := c.countingCNF_numerator_bits_length_le
  have hd : (2^(m+k+1)).bits.length ≤ m+k+2 := by
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    have hp : 0 < 2^(m+k+1) := pow_pos (by decide) _
    rw [show m+k+2=(m+k+1)+1 by omega,pow_succ]
    omega
  simp only [quadratureEncoding,List.length_append,encodeNat_length]
  omega

end BooleanCircuit

/-- Applied to any actually constructed circuit at the source precision, the canonical oracle answer is small. -/
theorem countAnswer_length_le_scale (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (c : BooleanCircuit m k) :
    (encodeNat c.countingCNF.modelCount).length ≤ 5*Φ.S m := by
  have h := c.countingCNF_answer_length_le
  have hs := Φ.input_widths_le_two_S m k hk
  have hp := Φ.S_pos m
  omega

theorem quadratureOutput_length_le_scale (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (c : BooleanCircuit m k) :
    (quadratureEncoding c.countingCNF m k).length ≤ 14*Φ.S m := by
  have h := c.countingCNF_quadratureEncoding_length_le
  have hs := Φ.input_widths_le_two_S m k hk
  have hp := Φ.S_pos m
  omega

end Autoformalization.ReLUQuadrature
