module

public import Autoformalization.ReLUQuadrature.MachineSumWordsIteration

/-! Tail-first execution of the literal sum circuit with alternating real RAM tables. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Actual accumulator/spare pointers after n unconditional swaps. -/
def sumWordsTables : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,T,O => (T,O)
  | n+1,T,O => ((sumWordsTables n T O).2,(sumWordsTables n T O).1)

theorem sumWordsTables_cases (n T O : ℕ) :
    sumWordsTables n T O=(T,O) ∨ sumWordsTables n T O=(O,T) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rcases ih with h | h <;> simp [sumWordsTables,h]

theorem BooleanCircuit.tailWordWiring_val (n B : ℕ) (i : Fin (n*B)) :
    (tailWordWiring n B i).val=B+i.val := by
  have he := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  change (finProdFinEquiv.symm i).2.val+B*(finProdFinEquiv.symm i).1.val=i.val at he
  simp only [tailWordWiring,wordWire_val,Fin.val_succ,Nat.mul_add,Nat.mul_one]
  omega

structure SumWordsLoopPost {m N n B : ℕ} (before after : MachineState)
    (base : GateChain m N) (wiring : Fin (n*(B+1)) → Fin N)
    (extra L T O G : ℕ) : Prop where
  pc_eq : after.pc=29
  halted_eq : after.halted=false
  count_eq : after.memory 13=extra
  input_pointer_eq : after.memory 15=L
  wire_eq : after.memory 8=N+(BooleanCircuit.sumWords n (B+1)).gateCount
  gate_pointer_eq : after.memory 12=G+3*(BooleanCircuit.sumWords n (B+1)).gateCount
  current_eq : after.memory 23=(sumWordsTables n T O).1
  spare_eq : after.memory 31=(sumWordsTables n T O).2
  records_eq : ∀ i, i<3*(BooleanCircuit.sumWords n (B+1)).gateCount →
    (base.splice (BooleanCircuit.sumWords n (B+1)).chain wiring).1.ramWords[base.ramWords.length+i]? =
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin (B+1), after.memory ((sumWordsTables n T O).1+i.val)=
    ((base.splice (BooleanCircuit.sumWords n (B+1)).chain wiring).2
      ((BooleanCircuit.sumWords n (B+1)).outputs i)).val
  metadata_eq : ∀ i∈[18,19,20,30], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉sumWordsScratch →
    (i<G ∨ G+3*(BooleanCircuit.sumWords n (B+1)).gateCount ≤ i) →
    (i<T ∨ T+(B+1) ≤ i) → (i<O ∨ O+(B+1) ≤ i) → after.memory i=before.memory i

/-- Join one checked actual adder to the exact source tail, retaining the literal RAM prefix. -/
theorem sumWordsLoopPost_step {m N n B extra L T O G : ℕ} (base : GateChain m N)
    (wiring : Fin ((n+1)*(B+1)) → Fin N) (s r result : MachineState)
    (hG : 32 ≤ G) (hTG : T+(B+1) ≤ G) (hOG : O+(B+1) ≤ G)
    (post : SumWordsLoopPost s r base (fun i => wiring (BooleanCircuit.tailWordWiring n (B+1) i))
      (extra+1) (L+(B+1)) T O G)
    (final : SumWordsIterationPost r result (B+1) L (sumWordsTables n T O).1 (sumWordsTables n T O).2
      (G+3*(BooleanCircuit.sumWords n (B+1)).gateCount) (N+(BooleanCircuit.sumWords n (B+1)).gateCount)
      (fun i => (wiring (BooleanCircuit.wordWire 0 i)).val)
      (fun i => ((base.splice (BooleanCircuit.sumWords n (B+1)).chain
        (fun j => wiring (BooleanCircuit.tailWordWiring n (B+1) j))).2
        ((BooleanCircuit.sumWords n (B+1)).outputs i)).val)) :
    SumWordsLoopPost s result base wiring extra L T O G := by
  let pair := sumWordsTables n T O
  have hsG : (BooleanCircuit.sumWords (n+1) (B+1)).gateCount=(BooleanCircuit.sumWords n (B+1)).gateCount+(16*(B+1)+1) := by
    rw [BooleanCircuit.sumWords_gateCount,show (BooleanCircuit.sumWords n (B+1)).gateCount=n*(16*(B+1)+1)+1 from BooleanCircuit.sumWords_gateCount n B]
    ring
  have hpairO : pair.2=T ∨ pair.2=O := by
    rcases sumWordsTables_cases n T O with h | h <;> simp [pair,h]
  have fm (i : ℕ) (hi : i∉sumWordsScratch)
      (hrec : i<G ∨ G+3*(BooleanCircuit.sumWords (n+1) (B+1)).gateCount ≤ i)
      (htab : i<T ∨ T+(B+1) ≤ i) (hout : i<O ∨ O+(B+1) ≤ i) : result.memory i=s.memory i := by
    rw [hsG] at hrec
    rw [final.memory_eq i hi (by omega) (by rcases hpairO with h | h <;> change i<pair.2 ∨ pair.2+(B+1) ≤ i <;> omega)]
    exact post.memory_eq i hi (by omega) htab hout
  have hlen : (base.splice (BooleanCircuit.sumWords n (B+1)).chain (fun j => wiring (BooleanCircuit.tailWordWiring n (B+1) j))).1.ramWords.length=base.ramWords.length+3*(BooleanCircuit.sumWords n (B+1)).gateCount := by
    rw [GateChain.ramWords_length,GateChain.ramWords_length,GateChain.splice_gateCount,Nat.mul_add]
    rfl
  refine ⟨final.pc_eq,final.halted_eq,?_,final.input_pointer_eq,?_,?_,
    final.current_eq,final.spare_eq,?_,?_,?_,final.input_eq.trans post.input_eq,
    final.answer_eq.trans post.answer_eq,final.output_eq.trans post.output_eq,
    final.query_eq.trans post.query_eq,final.history_eq.trans post.history_eq,fm⟩
  · rw [final.count_eq,post.count_eq]; omega
  · rw [final.wire_eq,hsG]; omega
  · rw [final.gate_pointer_eq,hsG]; omega
  · intro i hi
    rw [GateChain.splice_sumWords_cons_ramWords]
    by_cases ht : i<3*(BooleanCircuit.sumWords n (B+1)).gateCount
    · rw [List.getElem?_append_left (by rw [hlen]; omega)]
      have he := post.records_eq i ht
      rw [he]
      exact congrArg some (final.memory_eq _ (not_mem_sumWordsScratch _ (by omega)) (Or.inl (by omega))
        (Or.inr (by change pair.2+(B+1) ≤ G+i; rcases hpairO with h | h <;> omega))).symm
    · rw [List.getElem?_append_right (by rw [hlen]; omega),hlen]
      have hindex : base.ramWords.length+i-(base.ramWords.length+3*(BooleanCircuit.sumWords n (B+1)).gateCount)=i-3*(BooleanCircuit.sumWords n (B+1)).gateCount := by omega
      rw [hindex]
      change ([0,0,0]++rippleWordRecords (B+1) (N+(BooleanCircuit.sumWords n (B+1)).gateCount+1)
        (fun j => (wiring (BooleanCircuit.wordWire 0 j)).val)
        (fun j => ((base.splice (BooleanCircuit.sumWords n (B+1)).chain (fun j => wiring (BooleanCircuit.tailWordWiring n (B+1) j))).2 ((BooleanCircuit.sumWords n (B+1)).outputs j)).val) (N+(BooleanCircuit.sumWords n (B+1)).gateCount))[i-3*(BooleanCircuit.sumWords n (B+1)).gateCount]? = _
      have hb : i-3*(BooleanCircuit.sumWords n (B+1)).gateCount<([0,0,0]++rippleWordRecords (B+1) (N+(BooleanCircuit.sumWords n (B+1)).gateCount+1)
          (fun j => (wiring (BooleanCircuit.wordWire 0 j)).val)
          (fun j => ((base.splice (BooleanCircuit.sumWords n (B+1)).chain (fun j => wiring (BooleanCircuit.tailWordWiring n (B+1) j))).2 ((BooleanCircuit.sumWords n (B+1)).outputs j)).val) (N+(BooleanCircuit.sumWords n (B+1)).gateCount)).length := by
        simp only [List.length_append,List.length_cons,List.length_nil,rippleWordRecords_length]
        change i<3*(BooleanCircuit.sumWords (n+1) (B+1)).gateCount at hi
        rw [hsG] at hi
        omega
      rw [List.getElem?_eq_getElem hb,← final.records_eq _ hb]
      exact congrArg (fun j => some (result.memory j)) (by omega)
  · intro i
    rw [GateChain.splice_sumWords_cons_output]
    exact final.outputs_eq i
  · intro i hi
    exact (final.metadata_eq i hi).trans (post.metadata_eq i hi)

/-- A bounded tail-first iteration invariant. The actual initializer supplies the one false gate. -/
theorem machineSteps_sumWords_loop (tail : Program) (o : Oracle) {m N : ℕ} (base : GateChain m N)
    (n B : ℕ) (wiring : Fin (n*(B+1)) → Fin N) (s : MachineState)
    (extra L T O G cap : ℕ)
    (hp : s.pc=29) (hh : s.halted=false) (hc : s.memory 13=n+extra)
    (hptr : s.memory 15=L+n*(B+1)) (hB : s.memory 20=B+1)
    (hT : s.memory 23=T) (hO : s.memory 31=O) (hN : s.memory 8=N+1) (hG : s.memory 12=G+3)
    (hLbase : 32 ≤ L) (hTbase : 32 ≤ T) (hObase : 32 ≤ O)
    (hLG : L+n*(B+1) ≤ G) (hTG : T+(B+1) ≤ G) (hOG : O+(B+1) ≤ G)
    (hTL : T+(B+1) ≤ L ∨ L+n*(B+1) ≤ T)
    (hOL : O+(B+1) ≤ L ∨ L+n*(B+1) ≤ O) (hOT : O+(B+1) ≤ T ∨ T+(B+1) ≤ O)
    (hcC : n+extra ≤ cap)
    (hGC : G+3*(BooleanCircuit.sumWords n (B+1)).gateCount ≤ cap)
    (hNC : N+(BooleanCircuit.sumWords n (B+1)).gateCount ≤ cap)
    (hinputs : ∀ i : Fin (n*(B+1)), s.memory (L+i.val)=(wiring i).val)
    (hzero : ∀ i : Fin (B+1), s.memory (T+i.val)=N)
    (hrecords : ∀ i : Fin 3, s.memory (G+i.val)=0) :
    ∃ result, machineSteps (sumWordsMachinePrefix++tail) o (n*(194*(B+1)+26)) s=some result ∧
      SumWordsLoopPost s result base wiring extra L T O G ∧
      result.elapsed ≤ s.elapsed+40000*n*(B+2)*wordLength cap := by
  induction n generalizing s extra L with
  | zero =>
    refine ⟨s,by simp [machineSteps],?_,by simp⟩
    refine ⟨hp,hh,by simpa using hc,by simpa using hptr,?_,?_,hT,hO,?_,?_,
      fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩
    · simpa only [BooleanCircuit.sumWords_gateCount,Nat.zero_mul,Nat.zero_add] using hN
    · simpa only [BooleanCircuit.sumWords_gateCount,Nat.zero_mul,Nat.zero_add,Nat.mul_one] using hG
    · intro i hi
      simp only [BooleanCircuit.sumWords_gateCount,Nat.zero_mul,Nat.zero_add,Nat.mul_one] at hi
      rw [GateChain.splice_sumWords_nil_ramWords,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      rw [hrecords ⟨i,hi⟩]
      interval_cases i <;> rfl
    · intro i
      rw [GateChain.splice_sumWords_nil_output]
      exact hzero i
  | succ n ih =>
    let W := B+1
    let c := BooleanCircuit.sumWords n W
    let wt := fun i => wiring (BooleanCircuit.tailWordWiring n W i)
    let pair := sumWordsTables n T O
    have hcG : c.gateCount=n*(16*W+1)+1 := BooleanCircuit.sumWords_gateCount n B
    have hsG : (BooleanCircuit.sumWords (n+1) W).gateCount=c.gateCount+(16*W+1) := by
      rw [BooleanCircuit.sumWords_gateCount,hcG]
      ring
    have htailinputs (i : Fin (n*W)) : s.memory (L+W+i.val)=(wt i).val := by
      have he := hinputs (BooleanCircuit.tailWordWiring n W i)
      rw [BooleanCircuit.tailWordWiring_val] at he
      simpa only [Nat.add_assoc] using he
    obtain ⟨r,hr,post,rcost⟩ := ih wt s (extra+1) (L+W) hp hh (by omega)
      (by dsimp only [W]; rw [Nat.succ_mul] at hptr; omega) hB hT hO hN hG
      (by omega) (by dsimp only [W]; rw [Nat.succ_mul] at hLG; omega)
      (by dsimp only [W]; rw [Nat.succ_mul] at hTL; omega)
      (by dsimp only [W]; rw [Nat.succ_mul] at hOL; omega) (by omega)
      (by change G+3*c.gateCount ≤ cap; change G+3*(BooleanCircuit.sumWords (n+1) W).gateCount ≤ cap at hGC; rw [hsG] at hGC; omega)
      (by change N+c.gateCount ≤ cap; change N+(BooleanCircuit.sumWords (n+1) W).gateCount ≤ cap at hNC; rw [hsG] at hNC; omega)
      htailinputs hzero hrecords
    have hpair := sumWordsTables_cases n T O
    have hpairT : pair.1=T ∨ pair.1=O := by rcases hpair with h | h <;> simp [pair,h]
    have hpairO : pair.2=T ∨ pair.2=O := by rcases hpair with h | h <;> simp [pair,h]
    have hpairDisj : pair.2+W ≤ pair.1 ∨ pair.1+W ≤ pair.2 := by
      rcases hpair with h | h <;> simp only [pair,h] <;> omega
    have hleft (i : Fin W) : r.memory (L+i.val)=(wiring (BooleanCircuit.wordWire 0 i)).val := by
      rw [post.memory_eq _ (not_mem_sumWordsScratch _ (by omega)) (Or.inl (by dsimp only [W]; rw [Nat.succ_mul] at hLG; omega))
        (by dsimp only [W]; rw [Nat.succ_mul] at hTL; omega)
        (by dsimp only [W]; rw [Nat.succ_mul] at hOL; omega)]
      simpa only [BooleanCircuit.wordWire_val,Fin.val_zero,Nat.mul_zero,Nat.add_zero] using
        hinputs (BooleanCircuit.wordWire 0 i)
    obtain ⟨result,hfinal,final,finalCost⟩ := machineSteps_sumWords_iteration tail o r W L pair.1 pair.2
      (G+3*c.gateCount) (N+c.gateCount) cap
      (fun i => (wiring (BooleanCircuit.wordWire 0 i)).val)
      (fun i => ((base.splice c.chain wt).2 (c.outputs i)).val)
      post.pc_eq post.halted_eq (by rw [post.count_eq]; omega) (by rw [post.count_eq]; omega)
      post.input_pointer_eq ((post.metadata_eq 20 (by simp)).trans hB) post.current_eq post.spare_eq
      post.wire_eq post.gate_pointer_eq hLbase (by rcases hpairT with h | h <;> omega)
      (by rcases hpairO with h | h <;> omega)
      (by dsimp only [W]; rw [Nat.succ_mul] at hLG; omega)
      (by rcases hpairT with h | h <;> omega) (by rcases hpairO with h | h <;> omega)
      (by rcases hpairO with h | h <;> dsimp only [W] at * <;> rw [Nat.succ_mul] at hTL hOL <;> omega)
      hpairDisj
      (by change G+3*(BooleanCircuit.sumWords (n+1) W).gateCount ≤ cap at hGC; rw [hsG] at hGC; omega)
      (by change N+(BooleanCircuit.sumWords (n+1) W).gateCount ≤ cap at hNC; rw [hsG] at hNC; omega)
      hleft post.outputs_eq
      (fun i => by have hi := (wiring (BooleanCircuit.wordWire 0 i)).isLt; omega)
      (fun i => by
        have hi := ((base.splice c.chain wt).2 (c.outputs i)).isLt
        change _ < N+c.gateCount at hi
        change N+(BooleanCircuit.sumWords (n+1) W).gateCount ≤ cap at hNC
        rw [hsG] at hNC
        omega)
    refine ⟨result,?_,sumWordsLoopPost_step base wiring s r result (by omega) hTG hOG post final,?_⟩
    · rw [Nat.succ_mul,machineSteps_add,hr,Option.bind_some]
      exact hfinal
    · change result.elapsed ≤ s.elapsed+40000*(n+1)*(W+1)*wordLength cap
      change r.elapsed ≤ s.elapsed+40000*n*(W+1)*wordLength cap at rcost
      nlinarith only [rcost,finalCost]

end Autoformalization.ReLUQuadrature
