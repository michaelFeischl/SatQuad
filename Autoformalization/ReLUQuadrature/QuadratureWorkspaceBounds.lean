module

public import Autoformalization.ReLUQuadrature.CountOutputBounds
public import Autoformalization.ReLUQuadrature.MachineIncrementArray
public import Autoformalization.ReLUQuadrature.EncodingSize
import Mathlib.Tactic.Ring

/-! Source-scale bounds for the actual count-answer and rational-output workspace. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- The real answer payload and numerator padding require only a source-linear work budget. -/
theorem countNumerator_work_le_scale (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (c : BooleanCircuit m k) :
    c.countingCNF.modelCount.bits.length+m+1 ≤ 3*Φ.S m := by
  have hb := c.countingCNF_count_bits_length_le
  have hi := Φ.input_widths_le_two_S m k hk
  have hm := (Φ.m_add_two_le_B m).trans (Φ.B_le_S m)
  omega

/-- Actual allocated numerator length, including its leading zero and terminating zero padding. -/
theorem countNumerator_array_length_le_scale (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (c : BooleanCircuit m k) :
    (numeratorInitialBits c.countingCNF.modelCount m).length ≤ 3*Φ.S m := by
  rw [numeratorInitialBits_length]
  have hb := c.countingCNF_count_bits_length_le
  have hi := Φ.input_widths_le_two_S m k hk
  have hm := (Φ.m_add_two_le_B m).trans (Φ.B_le_S m)
  omega

/-- A single source cap covers the fixed heap origin and every actual numerator cell. -/
theorem countNumerator_heap_le_scale (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (c : BooleanCircuit m k) :
    32+(numeratorInitialBits c.countingCNF.modelCount m).length ≤ 64*Φ.S m := by
  have h := countNumerator_array_length_le_scale Φ m k hk c
  have hs := Φ.S_pos m
  omega

/-- The power emitter's actual exponent counters fit the same source scale. -/
theorem denominator_counter_le_scale (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    m+k+3 ≤ 2*Φ.S m := by
  have hm := (Φ.m_add_two_le_B m).trans (Φ.B_le_S m)
  omega

/-- A generic actual numerator-block cost bound is absorbed without bounding the represented count word. -/
theorem countNumerator_cost_le_scale (Φ : Network) (m k A : ℕ) (hk : k ≤ m)
    (c : BooleanCircuit m k) :
    A*(c.countingCNF.modelCount.bits.length+m+1)*wordLength (64*Φ.S m) ≤
      (3*A)*Φ.S m*wordLength (64*Φ.S m) := by
  have h := Nat.mul_le_mul_left A (countNumerator_work_le_scale Φ m k hk c)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    Nat.mul_le_mul_right (wordLength (64*Φ.S m)) h

/-- The real denominator-prefix bound has source-linear work and logarithmic address words. -/
theorem denominator_cost_le_scale (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    1000*(m+k+2)*wordLength (m+k+3) ≤ 2000*Φ.S m*wordLength (64*Φ.S m) := by
  have h := denominator_counter_le_scale Φ m k hk
  have hnum := Nat.mul_le_mul_left 1000 (show m+k+2 ≤ 2*Φ.S m by omega)
  have hword := wordLength_mono (show m+k+3 ≤ 64*Φ.S m by omega)
  have hprod := Nat.mul_le_mul hnum hword
  convert hprod using 1
  ring

end Autoformalization.ReLUQuadrature
