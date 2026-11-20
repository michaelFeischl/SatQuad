module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsBounds

/-! The complete operational theorem for the paper's exact existing neuron term batch. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem Layer.neuronTerms_batch_gateCount_eq {p n m : ℕ+} (layer : Layer p n m)
    (q B : ℕ) (row : Fin (m : ℕ)) :
    (BooleanCircuit.batch ((n : ℕ)*B) B ((n : ℕ)+1) (layer.neuronTerms q B row)).gateCount=
      2+neuronWeightsGateCount B (fun i => (layer.weight row i).val) := by
  rw [BooleanCircuit.batch_gateCount,Fin.sum_univ_succ]
  simp only [Layer.neuronTerms_zero,BooleanCircuit.constBits_gateCount,Layer.neuronTerms_succ,
    BooleanCircuit.compose_gateCount,BooleanCircuit.project_gateCount,Nat.zero_add,neuronWeightsGateCount]

structure NeuronTermsSourcePost {p n m : ℕ+} {a N B : ℕ} (before after : MachineState)
    (layer : Layer p n m) (row : Fin (m : ℕ)) (base : GateChain a N)
    (wiring : Fin ((n : ℕ)*B) → Fin N) (E P BP q L Q T O NT NU A H G : ℕ)
    extends NeuronTermsPost before after (fun i => (layer.weight row i).val)
      (fun i j => wiring (BooleanCircuit.wordWire i j)) (layer.bias row).val E P BP q L Q T O NT NU A H G where
  source_records_eq : ∀ i,
    i<3*(BooleanCircuit.batch ((n : ℕ)*B) B ((n : ℕ)+1) (layer.neuronTerms q B row)).gateCount →
    (base.splice (BooleanCircuit.batch ((n : ℕ)*B) B ((n : ℕ)+1) (layer.neuronTerms q B row)).chain wiring).1.ramWords[base.ramWords.length+i]?=
      some (after.memory (G+i))
  source_outputs_eq : ∀ i : Fin ((n : ℕ)+1), ∀ j : Fin B, after.memory (Q+i.val*B+j.val)=
    ((base.splice (BooleanCircuit.batch ((n : ℕ)*B) B ((n : ℕ)+1) (layer.neuronTerms q B row)).chain wiring).2
      ((BooleanCircuit.batch ((n : ℕ)*B) B ((n : ℕ)+1) (layer.neuronTerms q B row)).outputs
        (BooleanCircuit.wordWire i j))).val

/-- Source characterization consumes the actual generated data; no alternative neuron circuit is introduced. -/
theorem NeuronTermsPost.source {p n m : ℕ+} {a N B : ℕ} {before after : MachineState}
    (layer : Layer p n m) (row : Fin (m : ℕ)) (base : GateChain a N)
    (wiring : Fin ((n : ℕ)*B) → Fin N) (E P BP q L Q T O NT NU A H G : ℕ)
    (post : NeuronTermsPost before after (fun i => (layer.weight row i).val)
      (fun i j => wiring (BooleanCircuit.wordWire i j)) (layer.bias row).val E P BP q L Q T O NT NU A H G) :
    NeuronTermsSourcePost before after layer row base wiring E P BP q L Q T O NT NU A H G := by
  refine ⟨post,?_,?_⟩
  · intro i hi
    rw [layer.neuronTerms_batch_gateCount_eq] at hi
    rw [GateChain.splice_neuronTerms_batch_ramWords,neuronWeightsRecords_source,List.append_assoc,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact post.records_eq i (by omega)
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero,GateChain.splice_neuronTerms_batch_bias_output]
      exact post.bias_outputs_eq j
    · rw [GateChain.splice_wire_val,BooleanCircuit.batch_output_index_succ]
      change after.memory (Q+k.succ.val*B+j.val)=
        spliceWireIndex ((n : ℕ)*B) (N+2) (fun t => (wiring t).val)
          ((BooleanCircuit.batch ((n : ℕ)*B) B n (fun t =>
            (BooleanCircuit.signedMultiplier B (layer.weight row t).val).compose
              (BooleanCircuit.project (BooleanCircuit.wordWire t)))).outputs (BooleanCircuit.wordWire k j)).val
      rw [neuronWeightsOutput_source]
      simpa only [Fin.val_succ,Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using post.weight_outputs_eq k j

/-- All neuron terms are compiled from canonical coefficients with a uniform charged bit-cost bound. -/
theorem machineSteps_neuronTerms_source (tail : Program) (o : Oracle) {p n m : ℕ+} {a N B : ℕ}
    (layer : Layer p n m) (row : Fin (m : ℕ)) (base : GateChain a N)
    (wiring : Fin ((n : ℕ)*B) → Fin N) (s : MachineState)
    (E P BP q L Q T O NT NU A G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hE : s.memory 0=E) (hn : s.memory 10=(n : ℕ)) (hP : s.memory 13=P) (hBP : s.memory 14=BP)
    (hq : s.memory 17=q) (hL : s.memory 19=L) (hB : s.memory 20=B)
    (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hQ : s.memory (E+10)=Q) (hT : s.memory (E+11)=T) (hO : s.memory (E+12)=O)
    (hNT : s.memory (E+13)=NT) (hNU : s.memory (E+14)=NU) (hA : s.memory (E+19)=A)
    (hheaders : ∀ i : Fin 4, s.memory i.val ≤ cap)
    (hbsign : s.memory BP=(decide ((layer.bias row).val<0)).toNat)
    (hbmag : s.memory (BP+1)=(layer.bias row).val.natAbs)
    (hsign : ∀ i : Fin (n : ℕ), s.memory (P+2*i.val)=(decide ((layer.weight row i).val<0)).toNat)
    (hmag : ∀ i : Fin (n : ℕ), s.memory (P+2*i.val+1)=(layer.weight row i).val.natAbs)
    (hEbase : 32 ≤ E) (hPbase : 32 ≤ P) (hBPbase : 32 ≤ BP)
    (hPE : P+2*(n : ℕ) ≤ E) (hBPE : BP+2 ≤ E) (hEL : E+64 ≤ L) (hLQ : L+(n : ℕ)*B ≤ Q)
    (hQT : Q+((n : ℕ)+1)*B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT)
    (hNTNU : NT+B ≤ NU) (hNUA : NU+2*B ≤ A) (hAG : A+((p : ℕ)+1) ≤ G)
    (hqB : q ≤ B) (hpB : (p : ℕ) ≤ B) (hnC : (n : ℕ) ≤ cap)
    (hGC : G+3*(BooleanCircuit.batch ((n : ℕ)*B) B ((n : ℕ)+1) (layer.neuronTerms q B row)).gateCount ≤ cap)
    (hNC : N+(BooleanCircuit.batch ((n : ℕ)*B) B ((n : ℕ)+1) (layer.neuronTerms q B row)).gateCount ≤ cap)
    (hinputs : ∀ i : Fin (n : ℕ), ∀ j : Fin B,
      s.memory (L+i.val*B+j.val)=(wiring (BooleanCircuit.wordWire i j)).val) :
    ∃ result, machineSteps (neuronTermsPrefix++tail) o
        (neuronTermsFuel B q (fun i => (layer.weight row i).val)) s=some result ∧
      NeuronTermsSourcePost s result layer row base wiring E P BP q L Q T O NT NU A ((p : ℕ)+1) G ∧
      neuronTermsFuel B q (fun i => (layer.weight row i).val) ≤ 4500*((n : ℕ)+1)*(B*(p : ℕ)) ∧
      result.elapsed ≤ s.elapsed+3000000*((n : ℕ)+1)*(B*(p : ℕ))*wordLength cap := by
  obtain ⟨result,hr,post,hcost⟩ := machineSteps_neuronTerms tail o
    (fun i => (layer.weight row i).val) (fun i j => wiring (BooleanCircuit.wordWire i j))
    (layer.bias row).val s E P BP q L Q T O NT NU A ((p : ℕ)+1) G cap
    hp hh hE hn hP hBP hq hL hB hN hG hQ hT hO hNT hNU hA hheaders hbsign hbmag hsign hmag
    (fun i => (layer.weight row i).bits_length_le) hEbase hPbase hBPbase hPE hBPE hEL hLQ hQT hTO hONT
    hNTNU hNUA hAG hqB hnC
    (by rw [layer.neuronTerms_batch_gateCount_eq] at hGC; omega)
    (by rw [layer.neuronTerms_batch_gateCount_eq] at hNC; omega) hinputs
  refine ⟨result,hr,post.source layer row base wiring E P BP q L Q T O NT NU A ((p : ℕ)+1) G,
    neuronTermsFuel_le (layer.weight row) B q hpB,?_⟩
  exact hcost.trans (Nat.add_le_add_left (neuronTermsWork_le (layer.weight row) (layer.bias row) B cap hpB) s.elapsed)

end Autoformalization.ReLUQuadrature
