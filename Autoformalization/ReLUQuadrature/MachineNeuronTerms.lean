module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsRestore

/-! Complete actual bias-first neuron-term compilation from canonical parameter RAM. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def neuronTermsFuel (B q : ℕ) {n : ℕ} (coefficients : Fin n → ℤ) : ℕ :=
  70+(10*B+9*(B-q)+40+(if B=0 then 1 else 4))+neuronWeightsFuel B coefficients

def neuronTermsWork (B cap : ℕ) (bias : ℤ) {n : ℕ} (coefficients : Fin n → ℤ) : ℕ :=
  10000*(B+1)*(wordLength cap+wordLength bias.natAbs)+neuronWeightsWork B cap coefficients+1500*wordLength cap

structure NeuronTermsPost {n B N : ℕ} (before after : MachineState) (coefficients : Fin n → ℤ)
    (refs : Fin n → Fin B → Fin N) (bias : ℤ) (E P BP q L Q T O NT NU A H G : ℕ) : Prop where
  pc_eq : after.pc=744
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+2+neuronWeightsGateCount B coefficients
  gate_pointer_eq : after.memory 12=G+6+3*neuronWeightsGateCount B coefficients
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  count_port_eq : after.memory 10=n
  parameter_port_eq : after.memory 13=P+2*n
  bias_port_eq : after.memory 14=BP
  shift_port_eq : after.memory 17=q
  input_port_eq : after.memory 19=L
  records_eq : ∀ i, i<6+3*neuronWeightsGateCount B coefficients →
    ([0,0,0,0,1,0]++neuronWeightsRecords B (N+2) coefficients (fun j b => (refs j b).val))[i]?=
      some (after.memory (G+i))
  bias_outputs_eq : ∀ j : Fin B, after.memory (Q+j.val)=N+(signedBits B (bias*(2 : ℤ)^q) j).toNat
  weight_outputs_eq : ∀ i : Fin n, ∀ j : Fin B, after.memory (Q+B+i.val*B+j.val)=
    neuronWeightsOutput B (N+2) coefficients (fun a b => (refs a b).val) i j
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) → (i<E+40 ∨ E+51 ≤ i) →
    (i<Q ∨ Q+(n+1)*B ≤ i) → (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) →
    (i<NT ∨ NT+B ≤ i) → (i<NU ∨ NU+2*B ≤ i) → (i<A ∨ A+H ≤ i) →
    (i<G ∨ G+6+3*neuronWeightsGateCount B coefficients ≤ i) → after.memory i=before.memory i

/-- The closed744-command program emits every term itself; input and parameter premises describe actual RAM only. -/
theorem machineSteps_neuronTerms (tail : Program) (o : Oracle) {n B N : ℕ}
    (coefficients : Fin n → ℤ) (refs : Fin n → Fin B → Fin N) (bias : ℤ) (s : MachineState)
    (E P BP q L Q T O NT NU A H G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hE : s.memory 0=E) (hn : s.memory 10=n) (hP : s.memory 13=P) (hBP : s.memory 14=BP)
    (hq : s.memory 17=q) (hL : s.memory 19=L) (hB : s.memory 20=B)
    (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hQ : s.memory (E+10)=Q) (hT : s.memory (E+11)=T) (hO : s.memory (E+12)=O)
    (hNT : s.memory (E+13)=NT) (hNU : s.memory (E+14)=NU) (hA : s.memory (E+19)=A)
    (hheaders : ∀ i : Fin 4, s.memory i.val ≤ cap)
    (hbsign : s.memory BP=(decide (bias<0)).toNat) (hbmag : s.memory (BP+1)=bias.natAbs)
    (hsign : ∀ i : Fin n, s.memory (P+2*i.val)=(decide (coefficients i<0)).toNat)
    (hmag : ∀ i : Fin n, s.memory (P+2*i.val+1)=(coefficients i).natAbs)
    (hbits : ∀ i : Fin n, (coefficients i).natAbs.bits.length ≤ H)
    (hEbase : 32 ≤ E) (hPbase : 32 ≤ P) (hBPbase : 32 ≤ BP)
    (hPE : P+2*n ≤ E) (hBPE : BP+2 ≤ E) (hEL : E+64 ≤ L) (hLQ : L+n*B ≤ Q)
    (hQT : Q+(n+1)*B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT)
    (hNTNU : NT+B ≤ NU) (hNUA : NU+2*B ≤ A) (hAG : A+H ≤ G)
    (hqB : q ≤ B) (hnC : n ≤ cap)
    (hGC : G+6+3*neuronWeightsGateCount B coefficients ≤ cap)
    (hNC : N+2+neuronWeightsGateCount B coefficients ≤ cap)
    (hinputs : ∀ i : Fin n, ∀ j : Fin B, s.memory (L+i.val*B+j.val)=(refs i j).val) :
    ∃ result, machineSteps (neuronTermsPrefix++tail) o (neuronTermsFuel B q coefficients) s=some result ∧
      NeuronTermsPost s result coefficients refs bias E P BP q L Q T O NT NU A H G ∧
      result.elapsed ≤ s.elapsed+neuronTermsWork B cap bias coefficients := by
  have hQB : Q+B ≤ T := by simp only [Nat.succ_mul] at hQT; omega
  have hsave : ∀ pair∈neuronTermsSavePairs, s.memory pair.1 ≤ cap := by
    intro pair hpair
    simp only [neuronTermsSavePairs,List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hheaders ⟨1,by decide⟩
    · exact hheaders ⟨2,by decide⟩
    · exact hheaders ⟨3,by decide⟩
    all_goals simp only [hn,hP,hL,hBP,hq]; omega
  obtain ⟨b,hb,bp,bcost⟩ := machineSteps_neuronTerms_bias
    (neuronTermsLoopTest++neuronTermsLoopBody++neuronTermsRestore++tail) o
    (GateChain.inputs : GateChain N N) (fun i : Fin N => i) s E BP Q B q G cap bias
    hp hh hE hBP hQ hB hq hN hG hbsign hbmag hEbase hBPbase hBPE
    (by omega) (by omega) (by omega) (by omega) hqB hsave
  have bm (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i<E+40 ∨ E+51 ≤ i)
      (hq : i<Q ∨ Q+B ≤ i) (hg : i<G ∨ G+6 ≤ i) : b.memory i=s.memory i := bp.memory_eq i hi hm hq hg
  have bmeta (off : ℕ) (hoff : off<40) : b.memory (E+off)=s.memory (E+off) :=
    bm _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have bsaved (src off : ℕ) (hpair : (src,off)∈neuronTermsSavePairs) : b.memory (E+off)=s.memory src :=
    bp.saved_eq (src,off) hpair
  let nextRefs := fun i : Fin n => fun j : Fin B => (refs i j).castAdd 2
  have nextInput (i : Fin n) (j : Fin B) : b.memory (L+i.val*B+j.val)=(nextRefs i j).val := by
    have hidx : L+i.val*B+j.val<L+n*B := by
      have hm := Nat.mul_le_mul_right B (show i.val+1 ≤ n by omega)
      simp only [Nat.add_mul,Nat.one_mul] at hm
      have hj:=j.isLt
      omega
    rw [bm _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hinputs i j
  have nextSign (i : Fin n) : b.memory (P+2*i.val)=(decide (coefficients i<0)).toNat := by
    have hi:=i.isLt
    rw [bm _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hsign i
  have nextMag (i : Fin n) : b.memory (P+2*i.val+1)=(coefficients i).natAbs := by
    have hi:=i.isLt
    rw [bm _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hmag i
  obtain ⟨w,hw,wp,wcost⟩ := machineSteps_neuronTerms_weights neuronTermsBeforeLoop
    (neuronTermsRestore++tail) o coefficients nextRefs b E P L (Q+B) T O NT NU A H (G+6) cap
    neuronTermsBeforeLoop_length bp.pc_eq bp.halted_eq bp.base_eq bp.width_eq bp.wire_eq bp.gate_pointer_eq
    ((bsaved 10 43 (by simp [neuronTermsSavePairs])).trans hn) hnC
    ((bsaved 13 44 (by simp [neuronTermsSavePairs])).trans hP)
    ((bsaved 19 45 (by simp [neuronTermsSavePairs])).trans hL) bp.destination_eq
    ((bmeta 11 (by decide)).trans hT) ((bmeta 12 (by decide)).trans hO)
    ((bmeta 13 (by decide)).trans hNT) ((bmeta 14 (by decide)).trans hNU) ((bmeta 19 (by decide)).trans hA)
    nextSign nextMag hbits hEbase hPbase hPE hEL (by omega)
    (by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hQT)
    hTO hONT hNTNU hNUA (by omega) hGC hNC nextInput
  have wm (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i<E+43 ∨ E+47 ≤ i)
      (hd : i<Q+B ∨ Q+B+n*B ≤ i) (ht : i<T ∨ T+B ≤ i) (ho : i<O ∨ O+B ≤ i)
      (hnt : i<NT ∨ NT+B ≤ i) (hnu : i<NU ∨ NU+2*B ≤ i)
      (ha : i<A ∨ A+H ≤ i) (hg : i<G+6 ∨ G+6+3*neuronWeightsGateCount B coefficients ≤ i) :
      w.memory i=b.memory i := wp.memory_eq i hi hm hd ht ho hnt hnu ha hg
  have wsaved (src off : ℕ) (hpair : (src,off)∈neuronTermsSavePairs) (hoff : off<43 ∨ 47 ≤ off) :
      w.memory (E+off)=s.memory src := by
    have hbnd := neuronTermsSavePairs_valid (src,off) hpair
    rw [wm _ (Or.inr (by omega)) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact bsaved src off hpair
  have restoreValues : ∀ pair∈neuronTermsRestorePairs, w.memory (E+pair.2) ≤ cap := by
    intro pair hpair
    simp only [neuronTermsRestorePairs,List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wsaved 1 40 (by simp [neuronTermsSavePairs]) (Or.inl (by decide))]; exact hheaders ⟨1,by decide⟩
    · rw [wsaved 2 41 (by simp [neuronTermsSavePairs]) (Or.inl (by decide))]; exact hheaders ⟨2,by decide⟩
    · rw [wsaved 3 42 (by simp [neuronTermsSavePairs]) (Or.inl (by decide))]; exact hheaders ⟨3,by decide⟩
    · rw [wsaved 10 50 (by simp [neuronTermsSavePairs]) (Or.inr (by decide)),hn]; exact hnC
    · rw [wp.parameter_eq]; omega
    · rw [wsaved 14 47 (by simp [neuronTermsSavePairs]) (Or.inr (by decide)),hBP]; omega
    · rw [wsaved 17 48 (by simp [neuronTermsSavePairs]) (Or.inr (by decide)),hq]; omega
    · rw [wsaved 19 49 (by simp [neuronTermsSavePairs]) (Or.inr (by decide)),hL]; omega
  obtain ⟨result,hr,rp,rcost⟩ := machineSteps_neuronTerms_exit tail o w E cap wp.pc_eq wp.halted_eq
    wp.base_eq wp.count_eq hEbase (by omega) restoreValues
  have rm (i : ℕ) (hi : i=0 ∨ 32 ≤ i ∨ i=8 ∨ i=12 ∨ i=20) : result.memory i=w.memory i := rp.memory_eq i hi
  have rport (dst off : ℕ) (hpair : (dst,off)∈neuronTermsRestorePairs) : result.memory dst=w.memory (E+off) :=
    rp.ports_eq (dst,off) hpair
  refine ⟨result,?_,?_,?_⟩
  · rw [show neuronTermsFuel B q coefficients=
      (42+(10*B+9*(B-q)+40+(if B=0 then 1 else 4)))+(neuronWeightsFuel B coefficients+28) by
        unfold neuronTermsFuel; omega]
    have hbRun : machineSteps (neuronTermsPrefix++tail) o
        (42+(10*B+9*(B-q)+40+(if B=0 then 1 else 4))) s=some b := by
      simpa only [neuronTermsPrefix_phases,List.append_assoc] using hb
    have hwRun : machineSteps (neuronTermsPrefix++tail) o (neuronWeightsFuel B coefficients) b=some w := by
      simpa only [neuronTermsPrefix_phases,neuronTermsLoopBody,List.append_assoc] using hw
    rw [machineSteps_add,hbRun,Option.bind_some,machineSteps_add,hwRun,Option.bind_some]
    exact hr
  · refine ⟨rp.pc_eq,rp.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      rp.input_eq.trans (wp.input_eq.trans bp.input_eq),rp.answer_eq.trans (wp.answer_eq.trans bp.answer_eq),
      rp.output_eq.trans (wp.output_eq.trans bp.output_eq),rp.query_eq.trans (wp.query_eq.trans bp.query_eq),
      rp.history_eq.trans (wp.history_eq.trans bp.history_eq),?_⟩
    · exact (rm 0 (by simp)).trans wp.base_eq
    · exact (rm 20 (by simp)).trans wp.width_eq
    · exact (rm 8 (by simp)).trans wp.wire_eq
    · exact (rm 12 (by simp)).trans wp.gate_pointer_eq
    · intro i
      fin_cases i
      · exact (rm 0 (by simp)).trans (wp.base_eq.trans hE.symm)
      · exact (rport 1 40 (by simp [neuronTermsRestorePairs])).trans (wsaved 1 40 (by simp [neuronTermsSavePairs]) (Or.inl (by decide)))
      · exact (rport 2 41 (by simp [neuronTermsRestorePairs])).trans (wsaved 2 41 (by simp [neuronTermsSavePairs]) (Or.inl (by decide)))
      · exact (rport 3 42 (by simp [neuronTermsRestorePairs])).trans (wsaved 3 42 (by simp [neuronTermsSavePairs]) (Or.inl (by decide)))
    · exact (rport 10 50 (by simp [neuronTermsRestorePairs])).trans ((wsaved 10 50 (by simp [neuronTermsSavePairs]) (Or.inr (by decide))).trans hn)
    · exact (rport 13 44 (by simp [neuronTermsRestorePairs])).trans wp.parameter_eq
    · exact (rport 14 47 (by simp [neuronTermsRestorePairs])).trans ((wsaved 14 47 (by simp [neuronTermsSavePairs]) (Or.inr (by decide))).trans hBP)
    · exact (rport 17 48 (by simp [neuronTermsRestorePairs])).trans ((wsaved 17 48 (by simp [neuronTermsSavePairs]) (Or.inr (by decide))).trans hq)
    · exact (rport 19 49 (by simp [neuronTermsRestorePairs])).trans ((wsaved 19 49 (by simp [neuronTermsSavePairs]) (Or.inr (by decide))).trans hL)
    · intro i hi
      rw [rm (G+i) (Or.inr (Or.inl (by omega)))]
      by_cases hfirst : i<6
      · rw [List.getElem?_append_left (by exact hfirst)]
        rw [wm _ (Or.inr (by omega)) (Or.inr (by omega))
          (Or.inr (by simp only [Nat.succ_mul] at hQT; omega)) (Or.inr (by omega))
          (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))]
        have he := bp.records_eq i hfirst
        rw [GateChain.splice_constBits_ramWords] at he
        simpa only [GateChain.ramWords,GateChain.records,
          List.flatMap_nil,List.nil_append,List.length_nil,Nat.zero_add] using he
      · rw [List.getElem?_append_right (by exact Nat.le_of_not_gt hfirst)]
        change (neuronWeightsRecords B (N+2) coefficients (fun a b => (refs a b).val))[i-6]?=_
        have he := wp.records_eq (i-6) (by omega)
        change (neuronWeightsRecords B (N+2) coefficients (fun a b => (refs a b).val))[i-6]?=_ at he
        rw [he]
        exact congrArg (fun a => some (w.memory a)) (by omega)
    · intro j
      rw [rm (Q+j.val) (Or.inr (Or.inl (by omega)))]
      rw [wm _ (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inl (by have hj:=j.isLt; omega)) (Or.inl (by have hj:=j.isLt; omega))
        (Or.inl (by have hj:=j.isLt; omega)) (Or.inl (by have hj:=j.isLt; omega))
        (Or.inl (by have hj:=j.isLt; omega)) (Or.inl (by have hj:=j.isLt; omega))
        (Or.inl (by have hj:=j.isLt; omega)),bp.outputs_eq j,GateChain.splice_constBits_output]
    · intro i j
      rw [rm (Q+B+i.val*B+j.val) (Or.inr (Or.inl (by omega)))]
      exact wp.outputs_eq i j
    · intro i hi hm hd ht ho hnt hnu ha hg
      rw [rm i (by omega)]
      simp only [Nat.succ_mul] at hd
      rw [wm i hi (by omega) (by omega) ht ho hnt hnu ha (by omega)]
      exact bm i hi hm (by omega) (by omega)
  · unfold neuronTermsWork
    omega

end Autoformalization.ReLUQuadrature
