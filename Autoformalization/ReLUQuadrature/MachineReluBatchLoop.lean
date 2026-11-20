module

public import Autoformalization.ReLUQuadrature.MachineReluBatchIteration

/-! Forward induction over the actual ReLU-batch branch and word-emission loop. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure ReluBatchLoopPost (before after : MachineState) (n B L O T G N : ℕ)
    (inputs : Fin (n*B) → ℕ) : Prop where
  pc_eq : after.pc=61
  halted_eq : after.halted=false
  remaining_eq : after.memory 13=0
  input_pointer_eq : after.memory 15=L+n*B
  output_pointer_eq : after.memory 23=O+n*B
  width_eq : after.memory 20=B
  one_eq : after.memory 22=1
  mask_pointer_eq : after.memory 30=T
  wire_eq : after.memory 8=N+n*(B+1)
  gate_pointer_eq : after.memory 12=G+3*n*(B+1)
  records_eq : ∀ i (hi : i < (reluBatchWordRecords n B N inputs).length),
    after.memory (G+i)=(reluBatchWordRecords n B N inputs)[i]
  outputs_eq : ∀ i : Fin n, ∀ j : Fin B, after.memory (O+B*i.val+j.val)=N+i.val*(B+1)+1+j.val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a∉reluBatchScratch → (a < G ∨ G+3*n*(B+1) ≤ a) →
    (a < O ∨ O+n*B ≤ a) → (a < T ∨ T+B ≤ a) → after.memory a=before.memory a

theorem machineSteps_reluBatch_loop (tail : Program) (o : Oracle) (n B : ℕ) (hBpos : 0 < B)
    (s : MachineState) (L O T G N cap : ℕ) (inputs : Fin (n*B) → ℕ)
    (hp : s.pc=2) (hh : s.halted=false)
    (h13 : s.memory 13=n) (h15 : s.memory 15=L) (h23 : s.memory 23=O)
    (h20 : s.memory 20=B) (h22 : s.memory 22=1) (h30 : s.memory 30=T)
    (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hL : 32≤L) (hO : 32≤O) (hT : 32≤T) (hG : 32≤G)
    (hLG : L+n*B≤G) (hOG : O+n*B≤G) (hTG : T+B≤G)
    (hOL : O+n*B≤L ∨ L+n*B≤O) (hOT : O+n*B≤T ∨ T+B≤O) (hTL : T+B≤L ∨ L+n*B≤T)
    (hGC : G+3*n*(B+1)≤cap) (hNC : N+n*(B+1)≤cap)
    (hinputs : ∀ i : Fin (n*B), s.memory (L+i.val)=inputs i) (hvalues : ∀ i, inputs i≤cap) :
    ∃ result, machineSteps (reluBatchPrefix++tail) o (n*(21*B+38)+1) s=some result ∧
      ReluBatchLoopPost s result n B L O T G N inputs ∧
      result.elapsed≤s.elapsed+5000*n*(B+1)*wordLength cap+17 := by
  induction n generalizing s L O G N with
  | zero =>
    let result := reluBatchExitResult s
    refine ⟨result,?_,?_,?_⟩
    · simpa only [Nat.zero_mul,Nat.zero_add,result] using machineSteps_reluBatch_exit tail o s hp hh h13
    · refine ⟨rfl,hh,h13,?_,?_,h20,h22,h30,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
      · simpa only [result,reluBatchExitResult,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using h15
      · simpa only [result,reluBatchExitResult,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using h23
      · simpa only [result,reluBatchExitResult,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using h8
      · simpa only [result,reluBatchExitResult,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using h12
      · intro i hi
        simp [reluBatchWordRecords_zero] at hi
      · intro i
        exact i.elim0
      · intros
        rfl
    · simp [result,reluBatchExitResult]
  | succ n ih =>
    have hnB : (n+1)*B=n*B+B := by ring
    have hnG : 3*(n+1)*(B+1)=3*(B+1)+3*n*(B+1) := by ring
    have hnN : (n+1)*(B+1)=B+1+n*(B+1) := by ring
    rw [hnB] at hLG hOG hOL hOT hTL
    rw [hnG] at hGC
    rw [hnN] at hNC
    let headInputs : Fin B → ℕ := fun j => inputs (BooleanCircuit.wordWire 0 j)
    let tailInputs : Fin (n*B) → ℕ := fun i => inputs (BooleanCircuit.tailWordWiring n B i)
    have hcount : n+1≤cap := by
      have hmul := Nat.le_mul_of_pos_right (n+1) hBpos
      rw [hnB] at hmul
      omega
    obtain ⟨word,hword,wordPost,wordCost⟩ := machineSteps_reluBatch_iteration tail o s B n L O T G N cap
      headInputs hBpos hp hh h13 h15 h23 h20 h22 h30 h8 h12 hL hO hT hG
      (by omega) (by omega) hTG (by omega) (by omega) (by omega) (by omega) (by omega) hcount
      (fun j => by simpa only [headInputs,BooleanCircuit.wordWire_val,Fin.val_zero,Nat.mul_zero,
        Nat.add_zero,Nat.zero_add] using hinputs (BooleanCircuit.wordWire 0 j))
      (fun j => hvalues _)
    have nextInputs : ∀ i : Fin (n*B), word.memory (L+B+i.val)=tailInputs i := by
      intro i
      rw [wordPost.memory_eq _ (not_mem_reluBatchScratch _ (by omega)) (Or.inl (by omega))
        (by omega) (by omega)]
      have he := hinputs (BooleanCircuit.tailWordWiring n B i)
      have hv : (BooleanCircuit.tailWordWiring n B i).val=B+i.val := by
        have hx := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
        change (finProdFinEquiv.symm i).2.val+B*(finProdFinEquiv.symm i).1.val=i.val at hx
        simp only [BooleanCircuit.tailWordWiring,BooleanCircuit.wordWire_val,Fin.val_succ,Nat.mul_add,Nat.mul_one]
        omega
      simpa only [tailInputs,hv,Nat.add_assoc] using he
    obtain ⟨result,hr,post,rcost⟩ := ih word (L+B) (O+B) (G+3*(B+1)) (N+B+1) tailInputs
      wordPost.pc_eq wordPost.halted_eq wordPost.remaining_eq wordPost.input_pointer_eq wordPost.output_pointer_eq
      wordPost.width_eq wordPost.one_eq wordPost.mask_pointer_eq wordPost.wire_eq wordPost.gate_pointer_eq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) nextInputs (fun i => hvalues _)
    have hheadLen : (reluMaskWordRecords B N headInputs).length=3*(B+1) := by
      rw [reluMaskWordRecords_length,ite_eq_right (by omega)]
    have htailLen : (reluBatchWordRecords n B (N+B+1) tailInputs).length=n*(3*(B+1)) := by
      rw [reluBatchWordRecords_length,ite_eq_right (by omega)]
    have hrecords : reluBatchWordRecords (n+1) B N inputs=
        reluMaskWordRecords B N headInputs++reluBatchWordRecords n B (N+B+1) tailInputs := by
      rw [reluBatchWordRecords_succ,ite_eq_right (by omega)]
      rfl
    have preserveHead (a : ℕ) (ha : 32≤a) (hrec : a < G+3*(B+1))
        (hout : a < O+B ∨ O+B+n*B≤a) (ht : a < T ∨ T+B≤a) : result.memory a=word.memory a :=
      post.memory_eq a (not_mem_reluBatchScratch a ha) (Or.inl hrec) hout ht
    refine ⟨result,?_,?_,?_⟩
    · rw [show (n+1)*(21*B+38)+1=(21*B+38)+(n*(21*B+38)+1) by ring,
        machineSteps_add,hword,Option.bind_some]
      exact hr
    · refine ⟨post.pc_eq,post.halted_eq,post.remaining_eq,?_,?_,post.width_eq,post.one_eq,post.mask_pointer_eq,
        ?_,?_,?_,?_,post.input_eq.trans wordPost.input_eq,post.answer_eq.trans wordPost.answer_eq,
        post.output_eq.trans wordPost.output_eq,post.query_eq.trans wordPost.query_eq,
        post.history_eq.trans wordPost.history_eq,?_⟩
      · rw [post.input_pointer_eq,hnB]; omega
      · rw [post.output_pointer_eq,hnB]; omega
      · rw [post.wire_eq,hnN]; omega
      · rw [post.gate_pointer_eq,hnG]; omega
      · intro i hi
        have hi' : i < (reluMaskWordRecords B N headInputs++reluBatchWordRecords n B (N+B+1) tailInputs).length := by
          simpa only [hrecords] using hi
        apply Option.some.inj
        rw [←List.getElem?_eq_getElem hi,hrecords]
        by_cases hhead : i < (reluMaskWordRecords B N headInputs).length
        · rw [List.getElem?_append_left hhead,List.getElem?_eq_getElem hhead,
            preserveHead _ (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))]
          exact congrArg some (wordPost.records_eq i hhead)
        · have hj : i-3*(B+1) < (reluBatchWordRecords n B (N+B+1) tailInputs).length := by
            simp only [List.length_append,hheadLen] at hi'
            omega
          have he : G+3*(B+1)+(i-3*(B+1))=G+i := by rw [hheadLen] at hhead; omega
          have hc := post.records_eq (i-3*(B+1)) hj
          rw [he] at hc
          rw [List.getElem?_append_right (Nat.le_of_not_gt hhead),hheadLen,List.getElem?_eq_getElem hj]
          exact congrArg some hc
      · intro i j
        refine Fin.cases ?_ (fun k => ?_) i
        · simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,Nat.zero_mul]
          rw [preserveHead _ (by omega) (by omega) (Or.inl (by omega)) (by omega)]
          exact wordPost.outputs_eq j
        · have hc := post.outputs_eq k j
          simp only [Fin.val_succ]
          convert hc using 1 <;> congr 1 <;> ring
      · intro a ha hrec hout ht
        rw [post.memory_eq a ha (by rw [hnG] at hrec; omega) (by rw [hnB] at hout; omega) ht]
        exact wordPost.memory_eq a ha (by rw [hnG] at hrec; omega) (by rw [hnB] at hout; omega) ht
    · nlinarith only [wordCost,rcost]

end Autoformalization.ReLUQuadrature
