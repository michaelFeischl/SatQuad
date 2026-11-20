module

public import Autoformalization.ReLUQuadrature.MachineReluBatchLoop

/-! Actual complete ReLU-batch generation, with exact source circuit RAM and output ports. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def reluBatchFuel (n B : ℕ) : ℕ := if B=0 then 3 else n*(21*B+38)+3

structure ReluBatchMachinePost (before after : MachineState) (n B L O T G N : ℕ)
    (inputs : Fin (n*B) → ℕ) : Prop where
  pc_eq : after.pc=61
  halted_eq : after.halted=false
  remaining_eq : after.memory 13=0
  input_pointer_eq : after.memory 15=L+n*B
  output_pointer_eq : after.memory 23=O+n*B
  width_eq : after.memory 20=B
  mask_pointer_eq : after.memory 30=T
  wire_eq : after.memory 8=N+n*(if B=0 then 0 else B+1)
  gate_pointer_eq : after.memory 12=G+3*n*(if B=0 then 0 else B+1)
  records_eq : ∀ i (hi : i < (reluBatchWordRecords n B N inputs).length),
    after.memory (G+i)=(reluBatchWordRecords n B N inputs)[i]
  outputs_eq : ∀ i : Fin n, ∀ j : Fin B, after.memory (O+B*i.val+j.val)=N+i.val*(B+1)+1+j.val
  input_table_eq : ∀ i : Fin (n*B), after.memory (L+i.val)=inputs i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a∉reluBatchScratch → (a < G ∨ G+3*n*(if B=0 then 0 else B+1) ≤ a) →
    (a < O ∨ O+n*B ≤ a) → (a < T ∨ T+B ≤ a) → after.memory a=before.memory a

/-- Generate every ReLU word by the actual forward loop, with a genuine zero-width branch. -/
theorem machineSteps_reluBatch (tail : Program) (o : Oracle) (n B : ℕ)
    (s : MachineState) (L O T G N cap : ℕ) (inputs : Fin (n*B) → ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (h13 : s.memory 13=n) (h15 : s.memory 15=L) (h23 : s.memory 23=O)
    (h20 : s.memory 20=B) (h30 : s.memory 30=T) (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hL : 32≤L) (hO : 32≤O) (hT : 32≤T) (hG : 32≤G)
    (hLG : L+n*B≤G) (hOG : O+n*B≤G) (hTG : T+B≤G)
    (hOL : O+n*B≤L ∨ L+n*B≤O) (hOT : O+n*B≤T ∨ T+B≤O) (hTL : T+B≤L ∨ L+n*B≤T)
    (hGC : G+3*n*(if B=0 then 0 else B+1)≤cap) (hNC : N+n*(if B=0 then 0 else B+1)≤cap)
    (hinputs : ∀ i : Fin (n*B), s.memory (L+i.val)=inputs i) (hvalues : ∀ i, inputs i≤cap) :
    ∃ result, machineSteps (reluBatchPrefix++tail) o (reluBatchFuel n B) s=some result ∧
      ReluBatchMachinePost s result n B L O T G N inputs ∧
      result.elapsed≤s.elapsed+10000*(n+1)*(B+1)*wordLength cap := by
  by_cases hB : B=0
  · rcases hB with rfl
    let result := reluBatchZeroResult s
    have hm (a : ℕ) (ha : a≠13) : result.memory a=s.memory a := by
      simp [result,reluBatchZeroResult,MachineState.write,ha]
    refine ⟨result,machineSteps_reluBatch_zero tail o s hp hh h20,?_,?_⟩
    · refine ⟨rfl,hh,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
      · simp [result,reluBatchZeroResult,MachineState.write]
      · simpa using (hm 15 (by decide)).trans h15
      · simpa using (hm 23 (by decide)).trans h23
      · exact (hm 20 (by decide)).trans h20
      · exact (hm 30 (by decide)).trans h30
      · simpa using (hm 8 (by decide)).trans h8
      · simpa using (hm 12 (by decide)).trans h12
      · intro i hi
        rw [reluBatchWordRecords_length] at hi
        simp at hi
      · intro i j
        exact j.elim0
      · intro i
        have hi := i.isLt
        simp at hi
      · intro a ha _ _ _
        apply hm
        intro he
        subst a
        exact ha (by simp [reluBatchScratch])
    · have W := wordLength_pos cap
      change s.elapsed+55≤_
      simp only [Nat.zero_add,Nat.mul_one]
      nlinarith only [W,Nat.zero_le (n*wordLength cap)]
  · have hBpos : 0 < B := Nat.pos_of_ne_zero hB
    let initialized := reluBatchInitResult s
    have im (a : ℕ) (ha : a≠22) : initialized.memory a=s.memory a := by
      simp [initialized,reluBatchInitResult,MachineState.write,ha]
    obtain ⟨result,hr,post,rcost⟩ := machineSteps_reluBatch_loop tail o n B hBpos initialized L O T G N cap inputs rfl hh
      ((im 13 (by decide)).trans h13) ((im 15 (by decide)).trans h15) ((im 23 (by decide)).trans h23)
      ((im 20 (by decide)).trans h20) rfl ((im 30 (by decide)).trans h30)
      ((im 8 (by decide)).trans h8) ((im 12 (by decide)).trans h12) hL hO hT hG hLG hOG hTG hOL hOT hTL
      (by simpa only [hB,ite_false] using hGC) (by simpa only [hB,ite_false] using hNC)
      (fun i => (im _ (by omega)).trans (hinputs i)) hvalues
    have frame (a : ℕ) (ha : a∉reluBatchScratch) (hrec : a < G ∨ G+3*n*(B+1) ≤ a)
        (hout : a < O ∨ O+n*B ≤ a) (ht : a < T ∨ T+B ≤ a) : result.memory a=s.memory a := by
      rw [post.memory_eq a ha hrec hout ht]
      apply im
      intro he
      subst a
      exact ha (by simp [reluBatchScratch])
    refine ⟨result,?_,?_,?_⟩
    · rw [reluBatchFuel,ite_eq_right hB,show n*(21*B+38)+3=2+(n*(21*B+38)+1) by omega,
        machineSteps_add,machineSteps_reluBatch_init tail o s hp hh (by omega),Option.bind_some]
      exact hr
    · refine ⟨post.pc_eq,post.halted_eq,post.remaining_eq,post.input_pointer_eq,post.output_pointer_eq,
        post.width_eq,post.mask_pointer_eq,?_,?_,post.records_eq,post.outputs_eq,?_,
        post.input_eq,post.answer_eq,post.output_eq,post.query_eq,post.history_eq,?_⟩
      · simpa only [hB,ite_false] using post.wire_eq
      · simpa only [hB,ite_false] using post.gate_pointer_eq
      · intro i
        rw [frame _ (not_mem_reluBatchScratch _ (by omega)) (Or.inl (by omega)) (by omega) (by omega)]
        exact hinputs i
      · intro a ha hrec hout ht
        exact frame a ha (by simpa only [hB,ite_false] using hrec) hout ht
    · have W := wordLength_pos cap
      have WB := wordLength_mono (show B≤cap by omega)
      have initCost : initialized.elapsed≤s.elapsed+27*wordLength cap := by
        change s.elapsed+26+wordLength (s.memory 20)≤_
        rw [h20]
        clear * - W WB
        omega
      nlinarith only [rcost,initCost,W,Nat.zero_le (n*B*wordLength cap),Nat.zero_le (B*wordLength cap),
        Nat.zero_le (n*wordLength cap)]

/-- Actual generated words coincide with the existing source ReLU batch's RAM and dependent ports. -/
theorem machineSteps_reluBatch_splice (tail : Program) (o : Oracle) {P N : ℕ} (base : GateChain P N)
    (n B : ℕ) (wiring : Fin (n*B) → Fin N) (s : MachineState) (L O T G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (h13 : s.memory 13=n) (h15 : s.memory 15=L) (h23 : s.memory 23=O)
    (h20 : s.memory 20=B) (h30 : s.memory 30=T) (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hL : 32≤L) (hO : 32≤O) (hT : 32≤T) (hG : 32≤G)
    (hLG : L+n*B≤G) (hOG : O+n*B≤G) (hTG : T+B≤G)
    (hOL : O+n*B≤L ∨ L+n*B≤O) (hOT : O+n*B≤T ∨ T+B≤O) (hTL : T+B≤L ∨ L+n*B≤T)
    (hGC : G+3*n*(if B=0 then 0 else B+1)≤cap) (hNC : N+n*(if B=0 then 0 else B+1)≤cap)
    (hinputs : ∀ i : Fin (n*B), s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (reluBatchPrefix++tail) o (reluBatchFuel n B) s=some result ∧
      ReluBatchMachinePost s result n B L O T G N (fun i => (wiring i).val) ∧
      result.elapsed≤s.elapsed+10000*(n+1)*(B+1)*wordLength cap ∧
      (base.splice (BooleanCircuit.reluBatch n B).chain wiring).1.ramWords=
        base.ramWords++List.ofFn (fun i : Fin (reluBatchWordRecords n B N (fun j => (wiring j).val)).length =>
          result.memory (G+i.val)) ∧
      (∀ i : Fin n, ∀ j : Fin B, result.memory (O+B*i.val+j.val)=
        ((base.splice (BooleanCircuit.reluBatch n B).chain wiring).2
          ((BooleanCircuit.reluBatch n B).outputs (BooleanCircuit.wordWire i j))).val) := by
  have hv (i : Fin (n*B)) : (wiring i).val≤cap := by have h := (wiring i).isLt; omega
  obtain ⟨result,hr,post,hcost⟩ := machineSteps_reluBatch tail o n B s L O T G N cap
    (fun i => (wiring i).val) hp hh h13 h15 h23 h20 h30 h8 h12 hL hO hT hG hLG hOG hTG hOL hOT hTL hGC hNC hinputs hv
  refine ⟨result,hr,post,hcost,?_,?_⟩
  · rw [GateChain.splice_reluBatch_ramWords]
    congr 1
    symm
    calc
      _ = List.ofFn (fun i : Fin (reluBatchWordRecords n B N (fun j => (wiring j).val)).length =>
          (reluBatchWordRecords n B N (fun j => (wiring j).val))[i.val]'i.isLt) := by
        apply congrArg List.ofFn
        funext i
        exact post.records_eq i.val i.isLt
      _ = _ := by simp only [List.ofFn_getElem]
  · intro i j
    cases B with
    | zero => exact j.elim0
    | succ B => rw [post.outputs_eq,GateChain.splice_reluBatch_succ_output]

end Autoformalization.ReLUQuadrature
