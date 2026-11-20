module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsRecords

/-! Total forward execution over all real coefficient pairs and input-word table cells. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure NeuronWeightsPost {n B N : ℕ} (before after : MachineState) (coefficients : Fin n → ℤ)
    (refs : Fin n → Fin B → Fin N) (E P L D T O NT NU A H G : ℕ) : Prop where
  pc_eq : after.pc=102
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+neuronWeightsGateCount B coefficients
  gate_pointer_eq : after.memory 12=G+3*neuronWeightsGateCount B coefficients
  count_eq : after.memory (E+43)=0
  parameter_eq : after.memory (E+44)=P+2*n
  input_pointer_eq : after.memory (E+45)=L+n*B
  destination_eq : after.memory (E+46)=D+n*B
  records_eq : ∀ i, i<3*neuronWeightsGateCount B coefficients →
    (neuronWeightsRecords B N coefficients (fun j b => (refs j b).val))[i]?=some (after.memory (G+i))
  outputs_eq : ∀ i : Fin n, ∀ j : Fin B, after.memory (D+i.val*B+j.val)=
    neuronWeightsOutput B N coefficients (fun a b => (refs a b).val) i j
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) → (i<E+43 ∨ E+47 ≤ i) →
    (i<D ∨ D+n*B ≤ i) → (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) →
    (i<NT ∨ NT+B ≤ i) → (i<NU ∨ NU+2*B ≤ i) → (i<A ∨ A+H ≤ i) →
    (i<G ∨ G+3*neuronWeightsGateCount B coefficients ≤ i) → after.memory i=before.memory i

/-- The recursive proof follows actual decreasing RAM count; every coefficient executes the fixed body. -/
theorem machineSteps_neuronTerms_weights (pre tail : Program) (o : Oracle) {n B N : ℕ}
    (coefficients : Fin n → ℤ) (refs : Fin n → Fin B → Fin N) (s : MachineState)
    (E P L D T O NT NU A H G cap : ℕ)
    (hlen : pre.length=102) (hp : s.pc=102) (hh : s.halted=false)
    (hE : s.memory 0=E) (hB : s.memory 20=B) (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hcount : s.memory (E+43)=n) (hcountC : n ≤ cap)
    (hP : s.memory (E+44)=P) (hL : s.memory (E+45)=L) (hD : s.memory (E+46)=D)
    (hT : s.memory (E+11)=T) (hO : s.memory (E+12)=O) (hNT : s.memory (E+13)=NT)
    (hNU : s.memory (E+14)=NU) (hA : s.memory (E+19)=A)
    (hsign : ∀ i : Fin n, s.memory (P+2*i.val)=(decide (coefficients i<0)).toNat)
    (hmag : ∀ i : Fin n, s.memory (P+2*i.val+1)=(coefficients i).natAbs)
    (hbits : ∀ i : Fin n, (coefficients i).natAbs.bits.length ≤ H)
    (hEbase : 32 ≤ E) (hPbase : 32 ≤ P) (hPE : P+2*n ≤ E) (hEL : E+64 ≤ L)
    (hLD : L+n*B ≤ D) (hDT : D+n*B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT)
    (hNTNU : NT+B ≤ NU) (hNUA : NU+2*B ≤ A) (hAG : A+H ≤ G)
    (hGC : G+3*neuronWeightsGateCount B coefficients ≤ cap)
    (hNC : N+neuronWeightsGateCount B coefficients ≤ cap)
    (hinputs : ∀ i : Fin n, ∀ j : Fin B, s.memory (L+i.val*B+j.val)=(refs i j).val) :
    ∃ result, machineSteps
        (pre++neuronTermsLoopTest++neuronTermsProductSetup++relocateProgram 127 signedMultiplierPrefix++
          neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix++neuronTermsFooter++tail) o
        (neuronWeightsFuel B coefficients) s=some result ∧
      NeuronWeightsPost s result coefficients refs E P L D T O NT NU A H G ∧
      result.elapsed ≤ s.elapsed+neuronWeightsWork B cap coefficients := by
  induction n generalizing N s P L D G with
  | zero =>
    refine ⟨s,?_,?_,?_⟩
    · simp only [neuronWeightsFuel,Fin.sum_univ_zero,machineSteps]
    · refine ⟨hp,hh,hE,hB,?_,?_,hcount,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
      · simpa [neuronWeightsGateCount] using hN
      · simpa [neuronWeightsGateCount] using hG
      · simpa using hP
      · simpa using hL
      · simpa using hD
      · intro i hi; simp [neuronWeightsGateCount] at hi
      · intro i; exact i.elim0
      · intros; rfl
    · simp [neuronWeightsWork]
  | succ n ih =>
    let c := BooleanCircuit.signedMultiplier B (coefficients 0)
    let rest := fun i : Fin n => coefficients i.succ
    have hgate : neuronWeightsGateCount B coefficients=c.gateCount+neuronWeightsGateCount B rest :=
      neuronWeightsGateCount_cons B n coefficients
    have hb0 := hbits 0
    have hfirst : L+B ≤ D ∧ D+B ≤ T := by
      simp only [Nat.succ_mul] at hLD hDT
      omega
    have hDTall : D+B+n*B ≤ T := by simp only [Nat.succ_mul] at hDT; omega
    obtain ⟨u,hu,up,ucost⟩ := machineSteps_neuronTerms_coefficient pre tail o
      (GateChain.inputs : GateChain N N) (refs 0) s (coefficients 0) E (n+1) P L D T O NT NU A G cap
      hlen hp hh hE hB hN hG hcount (by omega) hcountC hP hL hD hT hO hNT hNU hA
      (by simpa using hsign 0) (by simpa using hmag 0) hEbase hPbase (by omega) hEL
      hfirst.1 hfirst.2 hTO hONT hNTNU hNUA (by omega)
      (by rw [hgate] at hGC; change G+3*c.gateCount ≤ cap; omega)
      (by rw [hgate] at hNC; change N+c.gateCount ≤ cap; omega)
      (by intro j; simpa using hinputs 0 j)
    have um (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i<E+43 ∨ E+47 ≤ i)
        (hd : i<D ∨ D+B ≤ i) (ht : i<T ∨ T+B ≤ i) (ho : i<O ∨ O+B ≤ i)
        (hnt : i<NT ∨ NT+B ≤ i) (hnu : i<NU ∨ NU+2*B ≤ i)
        (ha : i<A ∨ A+H ≤ i) (hg : i<G ∨ G+3*c.gateCount ≤ i) : u.memory i=s.memory i :=
      up.memory_eq i hi hm hd ht ho hnt hnu (by omega) hg
    have umeta (off : ℕ) (hoff : off<40) : u.memory (E+off)=s.memory (E+off) :=
      um _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    let nextRefs := fun i : Fin n => fun j : Fin B => (refs i.succ j).castAdd c.gateCount
    have nextSign (i : Fin n) : u.memory (P+2+2*i.val)=(decide (rest i<0)).toNat := by
      have hi := i.isLt
      rw [um _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simpa [rest,Fin.val_succ,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hsign i.succ
    have nextMag (i : Fin n) : u.memory (P+2+2*i.val+1)=(rest i).natAbs := by
      have hi := i.isLt
      rw [um _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simpa [rest,Fin.val_succ,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hmag i.succ
    have nextInput (i : Fin n) (j : Fin B) : u.memory (L+B+i.val*B+j.val)=(nextRefs i j).val := by
      have hidx : L+B+i.val*B+j.val<L+(n+1)*B := by
        have hm := Nat.mul_le_mul_right B (show i.val+1 ≤ n by omega)
        simp only [Nat.add_mul,Nat.one_mul] at hm
        have hj := j.isLt
        simp only [Nat.add_mul,Nat.one_mul]
        omega
      rw [um _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      simpa [nextRefs,Fin.val_succ,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hinputs i.succ j
    obtain ⟨result,hr,rp,rcost⟩ := ih rest nextRefs u (P+2) (L+B) (D+B) (G+3*c.gateCount)
      up.pc_eq up.halted_eq up.base_eq up.width_eq up.wire_eq up.pointer_eq
      (by simpa using up.count_eq) (by omega) up.parameter_eq up.input_pointer_eq up.destination_eq
      ((umeta 11 (by decide)).trans hT) ((umeta 12 (by decide)).trans hO)
      ((umeta 13 (by decide)).trans hNT) ((umeta 14 (by decide)).trans hNU) ((umeta 19 (by decide)).trans hA)
      nextSign nextMag (fun i => hbits i.succ) (by omega) (by omega) (by omega)
      (by simp only [Nat.succ_mul] at hLD; omega)
      (by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hDT)
      (by omega) (by rw [hgate] at hGC; omega) (by rw [hgate] at hNC; omega) nextInput
    have fm (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i<E+43 ∨ E+47 ≤ i)
        (hd : i<D ∨ D+(n+1)*B ≤ i) (ht : i<T ∨ T+B ≤ i) (ho : i<O ∨ O+B ≤ i)
        (hnt : i<NT ∨ NT+B ≤ i) (hnu : i<NU ∨ NU+2*B ≤ i)
        (ha : i<A ∨ A+H ≤ i) (hg : i<G ∨ G+3*neuronWeightsGateCount B coefficients ≤ i) : result.memory i=s.memory i := by
      simp only [Nat.succ_mul] at hd
      rw [hgate] at hg
      rw [rp.memory_eq i hi hm (by omega) ht ho hnt hnu ha (by omega)]
      exact um i hi hm (by omega) ht ho hnt hnu ha (by omega)
    refine ⟨result,?_,?_,?_⟩
    · rw [neuronWeightsFuel_cons,machineSteps_add,hu,Option.bind_some]
      exact hr
    · refine ⟨rp.pc_eq,rp.halted_eq,rp.base_eq,rp.width_eq,?_,?_,rp.count_eq,?_,?_,?_,?_,?_,
        rp.input_eq.trans up.input_eq,rp.answer_eq.trans up.answer_eq,rp.output_eq.trans up.output_eq,
        rp.query_eq.trans up.query_eq,rp.history_eq.trans up.history_eq,fm⟩
      · rw [rp.wire_eq,hgate]; omega
      · rw [rp.gate_pointer_eq,hgate]; omega
      · rw [rp.parameter_eq]; omega
      · rw [rp.input_pointer_eq,Nat.succ_mul]; omega
      · rw [rp.destination_eq,Nat.succ_mul]; omega
      · intro i hi
        rw [hgate] at hi
        rw [neuronWeightsRecords]
        by_cases hfirst : i<3*c.gateCount
        · rw [List.getElem?_append_left (by rw [spliceRecords_words_length]; change i<3*c.gateCount; exact hfirst)]
          have he := up.records_eq i hfirst
          simp only [GateChain.ramWords,GateChain.splice_records,List.flatMap_append] at he
          change ((([] : List ℕ)++(c.chain.spliceRecords N (fun j => (refs 0 j).val)).flatMap GateRecord.words)[0+i]?)=_ at he
          simp only [List.nil_append,Nat.zero_add] at he
          rw [he]
          exact congrArg some (rp.memory_eq (G+i) (Or.inr (by omega)) (Or.inr (by omega))
            (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
            (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))).symm
        · rw [List.getElem?_append_right (by rw [spliceRecords_words_length]; change 3*c.gateCount ≤ i; omega),spliceRecords_words_length]
          change (neuronWeightsRecords B (N+c.gateCount) rest (fun a b => (refs a.succ b).val))[i-3*c.gateCount]?=_
          have he := rp.records_eq (i-3*c.gateCount) (by omega)
          change (neuronWeightsRecords B (N+c.gateCount) rest (fun a b => (refs a.succ b).val))[i-3*c.gateCount]?=_ at he
          rw [he]
          exact congrArg (fun a => some (result.memory a)) (by omega)
      · intro i j
        refine Fin.cases ?_ (fun a => ?_) i
        · rw [show (0 : Fin (n+1)).val=0 from rfl,Nat.zero_mul,Nat.add_zero]
          rw [rp.memory_eq (D+j.val) (Or.inr (by omega)) (Or.inr (by omega))
            (Or.inl (by have hj:=j.isLt; omega)) (Or.inl (by have hj:=j.isLt; omega))
            (Or.inl (by have hj:=j.isLt; omega)) (Or.inl (by have hj:=j.isLt; omega))
            (Or.inl (by have hj:=j.isLt; omega)) (Or.inl (by have hj:=j.isLt; omega))
            (Or.inl (by have hj:=j.isLt; omega)),up.outputs_eq j,GateChain.splice_wire_val]
          rfl
        · have he := rp.outputs_eq a j
          simpa only [neuronWeightsOutput,Fin.cases_succ,Fin.val_succ,Nat.add_mul,Nat.one_mul,
            Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,nextRefs,Fin.val_castAdd,rest] using he
    · rw [neuronWeightsWork_cons]
      dsimp only [rest] at rcost
      omega

end Autoformalization.ReLUQuadrature
