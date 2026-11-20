module

public import Autoformalization.ReLUQuadrature.MachineNeuronTerms

/-! Uniform actual fuel and bit-cost absorption for source-bounded neuron coefficients. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem neuron_signedMultiplierFuel_le (B : ℕ) (z : ℤ) :
    signedMultiplierFuel B z ≤ 700*(B+1)*(z.natAbs.bits.length+1) := by
  have hu := unsignedMultiplierFuel_le B z.natAbs
  have hK : B+1 ≤ (B+1)*(z.natAbs.bits.length+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hd : (if B=0 then 1 else 4) ≤ 4 := by split <;> omega
  unfold signedMultiplierFuel
  split <;> nlinarith only [hu,hK,hd]

theorem neuron_coefficient_fuel_le {p : ℕ+} (a : Coefficient p) (B : ℕ) (hpB : (p : ℕ) ≤ B) :
    signedMultiplierFuel B a.val ≤ 4200*(B*(p : ℕ)) := by
  have hp := p.pos
  have hB : 0<B := hp.trans_le hpB
  have hbits := a.bits_length_le
  have hprod := Nat.mul_le_mul (show B+1 ≤ 2*B by omega)
    (show a.val.natAbs.bits.length+1 ≤ 3*(p : ℕ) by omega)
  have hf := neuron_signedMultiplierFuel_le B a.val
  nlinarith only [hprod,hf]

theorem neuronTermsFuel_le {p : ℕ+} {n : ℕ} (coefficients : Fin n → Coefficient p)
    (B q : ℕ) (hpB : (p : ℕ) ≤ B) :
    neuronTermsFuel B q (fun i => (coefficients i).val) ≤ 4500*(n+1)*(B*(p : ℕ)) := by
  have hp := p.pos
  have hB : 0<B := hp.trans_le hpB
  have hBP : B ≤ B*(p : ℕ) := Nat.le_mul_of_pos_right B hp
  have hsum : neuronWeightsFuel B (fun i => (coefficients i).val) ≤ n*(4300*(B*(p : ℕ))) := by
    unfold neuronWeightsFuel
    calc
      _ ≤ ∑ _i : Fin n, 4300*(B*(p : ℕ)) := Finset.sum_le_sum (fun i _ => by
        dsimp only
        have hf := neuron_coefficient_fuel_le (coefficients i) B hpB
        omega)
      _ = _ := by simp
  have hd : (if B=0 then 1 else 4) ≤ 4 := by split <;> omega
  unfold neuronTermsFuel
  have hsub : B-q ≤ B := Nat.sub_le _ _
  nlinarith only [hsum,hd,hsub,hBP,hB,Nat.zero_le (n*(B*(p : ℕ)))]

theorem neuronTermsWork_le {p : ℕ+} {n : ℕ} (coefficients : Fin n → Coefficient p)
    (bias : Coefficient p) (B cap : ℕ) (hpB : (p : ℕ) ≤ B) :
    neuronTermsWork B cap bias.val (fun i => (coefficients i).val) ≤
      3000000*(n+1)*(B*(p : ℕ))*wordLength cap := by
  have hp := p.pos
  have hB : 0<B := hp.trans_le hpB
  have hW := wordLength_pos cap
  have hBP : B ≤ B*(p : ℕ) := Nat.le_mul_of_pos_right B hp
  have hBW : B*(p : ℕ) ≤ B*(p : ℕ)*wordLength cap := Nat.le_mul_of_pos_right _ hW
  have hone : 0<B*(p : ℕ) := Nat.mul_pos hB hp
  have hWW : wordLength cap ≤ B*(p : ℕ)*wordLength cap := Nat.le_mul_of_pos_left _ hone
  have hscale := Nat.mul_le_mul_right (wordLength cap) hBP
  have hsum : neuronWeightsWork B cap (fun i => (coefficients i).val) ≤
      n*(2200000*(B*(p : ℕ))*wordLength cap) := by
    unfold neuronWeightsWork
    calc
      _ ≤ ∑ _i : Fin n, 2200000*(B*(p : ℕ))*wordLength cap := Finset.sum_le_sum (fun i _ => by
        dsimp only
        have hc := signedMultiplier_coefficient_work_le (coefficients i) B cap hpB
        have hf := neuron_coefficient_fuel_le (coefficients i) B hpB
        nlinarith only [hc,hf,hBW,hscale,hWW])
      _ = _ := by simp
  have hbias := coefficient_word_work_le bias B cap hB
  unfold neuronTermsWork
  nlinarith only [hsum,hbias,hWW,Nat.zero_le (n*(B*(p : ℕ))*wordLength cap)]

end Autoformalization.ReLUQuadrature
