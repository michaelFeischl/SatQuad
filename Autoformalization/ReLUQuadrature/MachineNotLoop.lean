module

public import Autoformalization.ReLUQuadrature.MachineNotLoopSteps
public import Autoformalization.ReLUQuadrature.WordGateRecords

/-! Actual whole-word generation of the literal source bitwise-NOT circuit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def notWordRecords (B : ℕ) (inputs : Fin B → ℕ) : List ℕ :=
  (List.ofFn (fun i => (⟨1,inputs i,0⟩ : GateRecord))).flatMap GateRecord.words

theorem notWordRecords_length (B : ℕ) (inputs : Fin B → ℕ) :
    (notWordRecords B inputs).length = 3*B := by
  induction B with
  | zero => simp [notWordRecords]
  | succ B ih =>
    simp only [notWordRecords, List.ofFn_succ', List.concat_eq_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, GateRecord.words_length]
    change (notWordRecords B (fun i => inputs i.castSucc)).length+3 = _
    rw [ih]
    omega

theorem notWordRecords_succ (B : ℕ) (inputs : Fin (B+1) → ℕ) :
    notWordRecords (B+1) inputs = notWordRecords B (fun i => inputs i.castSucc) ++ [1,inputs (Fin.last B),0] := by
  simp only [notWordRecords, List.ofFn_succ', List.concat_eq_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, GateRecord.words]

theorem NotIterationPost.memory_outside {s t : MachineState} (h : NotIterationPost s t)
    (i : ℕ) (hi : i ∉ notScratch) (ho : i ≠ s.memory 5)
    (hg : i < s.memory 12 ∨ s.memory 12+3 ≤ i) : t.memory i = s.memory i := by
  rw [h.memory_eq i hi, storeWordsMemory_outside _ _ _ _ (by simpa using hg)]
  simp [ho]

theorem NotIterationPost.heap {s t : MachineState} (h : NotIterationPost s t)
    (hG : 32 ≤ s.memory 12) (i : Fin 3) :
    t.memory (s.memory 12+i.val) = ([1,s.memory (s.memory 4),0] : List ℕ)[i.val] := by
  rw [h.memory_eq _ (not_mem_notScratch _ (by omega))]
  exact storeWordsMemory_get (fun a => if a = s.memory 5 then s.memory 8 else s.memory a)
    (s.memory 12) [1,s.memory (s.memory 4),0] i

theorem NotIterationPost.output {s t : MachineState} (h : NotIterationPost s t)
    (hO : 32 ≤ s.memory 5) (hOG : s.memory 5 < s.memory 12) :
    t.memory (s.memory 5) = s.memory 8 := by
  rw [h.memory_eq _ (not_mem_notScratch _ hO), storeWordsMemory_outside _ _ _ _ (Or.inl hOG)]
  simp

structure NotPartialPost (before after : MachineState) (B extra L O G n : ℕ)
    (inputs : Fin B → ℕ) : Prop where
  pc_eq : after.pc = 3
  halted_eq : after.halted = false
  input_pointer_eq : after.memory 4 = L+B
  output_pointer_eq : after.memory 5 = O+B
  count_eq : after.memory 6 = extra
  wire_eq : after.memory 8 = n+B
  pointer_eq : after.memory 12 = G+3*B
  one_eq : after.memory 14 = 1
  tag_eq : after.memory 9 = 1
  zero_eq : after.memory 11 = 0
  records_eq : ∀ i (hi : i < (notWordRecords B inputs).length),
    after.memory (G+i) = (notWordRecords B inputs)[i]
  outputs_eq : ∀ i : Fin B, after.memory (O+i.val) = n+i.val
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ∉ notScratch → (i < G ∨ G+3*B ≤ i) →
    (i < O ∨ O+B ≤ i) → after.memory i = before.memory i

theorem NotPartialPost.succ {s middle result : MachineState} {B extra L O G n : ℕ}
    {inputs : Fin (B+1) → ℕ}
    (low : NotPartialPost s middle B (extra+1) L O G n (fun i => inputs i.castSucc))
    (step : NotIterationPost middle result) (hG : 32 ≤ G) (hO : 32 ≤ O)
    (hOG : O+(B+1) ≤ G) (hinput : middle.memory (L+B) = inputs (Fin.last B)) :
    NotPartialPost s result (B+1) extra L O G n inputs := by
  have hword : [1,middle.memory (middle.memory 4),0] = [1,inputs (Fin.last B),0] := by
    rw [low.input_pointer_eq, hinput]
  refine ⟨step.pc_eq, step.halted_eq, ?_, ?_, ?_, ?_, ?_, step.one_eq, step.tag_eq, step.zero_eq,
    ?_, ?_, step.input_eq.trans low.input_eq, step.answer_eq.trans low.answer_eq,
    step.output_eq.trans low.output_eq, step.query_eq.trans low.query_eq,
    step.history_eq.trans low.history_eq, ?_⟩
  · rw [step.input_pointer_eq, low.input_pointer_eq]; omega
  · rw [step.output_pointer_eq, low.output_pointer_eq]; omega
  · rw [step.count_eq, low.count_eq]; omega
  · rw [step.wire_eq, low.wire_eq]; omega
  · rw [step.pointer_eq, low.pointer_eq]; omega
  · intro i hi
    simp only [notWordRecords_succ] at hi ⊢
    by_cases hilow : i < (notWordRecords B (fun j => inputs j.castSucc)).length
    · rw [List.getElem_append_left hilow]
      have hiB : i < 3*B := by simpa only [notWordRecords_length] using hilow
      rw [step.memory_outside _ (not_mem_notScratch _ (by omega))
        (by rw [low.output_pointer_eq]; omega) (by rw [low.pointer_eq]; left; omega)]
      exact low.records_eq i hilow
    · rw [List.getElem_append_right (by omega)]
      have hi3 : i-3*B < 3 := by simp only [List.length_append, notWordRecords_length, List.length_cons, List.length_nil] at hi hilow; omega
      have he := step.heap (by rw [low.pointer_eq]; omega) ⟨i-3*B,hi3⟩
      simp only [hword, low.pointer_eq] at he
      simp only [notWordRecords_length]
      have hiB : 3*B ≤ i := by simpa only [notWordRecords_length] using Nat.le_of_not_gt hilow
      have ha : G+3*B+(i-3*B)=G+i := by omega
      rw [ha] at he
      exact he
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have he := step.output (by rw [low.output_pointer_eq]; omega)
        (by rw [low.output_pointer_eq, low.pointer_eq]; omega)
      simpa only [low.output_pointer_eq, low.wire_eq, Fin.val_last] using he
    · rw [step.memory_outside _ (not_mem_notScratch _ (by omega))
        (by rw [low.output_pointer_eq]; simp only [Fin.val_castSucc]; omega)
        (by rw [low.pointer_eq]; left; simp only [Fin.val_castSucc]; omega)]
      exact low.outputs_eq j
  · intro i hi hrec hout
    rw [step.memory_outside i hi (by rw [low.output_pointer_eq]; omega)
      (by rw [low.pointer_eq]; omega)]
    exact low.memory_eq i hi (by omega) (by omega)

/-- Generate the first B source gates, leaving an arbitrary extra count pending. -/
theorem machineSteps_not_partial (tail : Program) (oracle : Oracle)
    (B extra L O G n cap : ℕ) (inputs : Fin B → ℕ) (s : MachineState)
    (hpc : s.pc = 3) (hh : s.halted = false) (hone : s.memory 14 = 1)
    (htag : s.memory 9 = 1) (hzero : s.memory 11 = 0)
    (h4 : s.memory 4 = L) (h5 : s.memory 5 = O) (h6 : s.memory 6 = B+extra)
    (h8 : s.memory 8 = n) (h12 : s.memory 12 = G)
    (hL : 32 ≤ L) (hO : 32 ≤ O) (hG : 32 ≤ G)
    (hLG : L+B ≤ G) (hOG : O+B ≤ G) (hOL : O+B ≤ L ∨ L+B ≤ O)
    (hGC : G+3*B ≤ cap) (hnC : n+B ≤ cap) (hcountC : B+extra ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val) = inputs i)
    (hvalues : ∀ i, inputs i ≤ cap) :
    ∃ result, machineSteps (notMachinePrefix++tail) oracle (14*B) s = some result ∧
      NotPartialPost s result B extra L O G n inputs ∧
      result.elapsed ≤ s.elapsed+400*B*wordLength cap := by
  induction B generalizing extra s with
  | zero =>
    refine ⟨s, rfl, ?_, by simp⟩
    refine ⟨hpc, hh, ?_, ?_, ?_, ?_, ?_, hone, htag, hzero, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simpa using h4
    · simpa using h5
    · simpa using h6
    · simpa using h8
    · simpa using h12
    · intro i hi
      simp only [notWordRecords_length, Nat.mul_zero, Nat.not_lt_zero] at hi
    · intro i; exact Fin.elim0 i
    · intros; rfl
  | succ B ih =>
    obtain ⟨middle, hmRun, low, hmCost⟩ := ih (extra+1) (fun i => inputs i.castSucc) s
      hpc hh hone htag hzero h4 h5 (by omega) h8 h12
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i => hinputs i.castSucc) (fun i => hvalues i.castSucc)
    have hlast : middle.memory (L+B) = inputs (Fin.last B) := by
      rw [low.memory_eq _ (not_mem_notScratch _ (by omega)) (Or.inl (by omega)) (by omega)]
      exact hinputs (Fin.last B)
    have hload : middle.memory (middle.memory 4) = inputs (Fin.last B) := by
      rw [low.input_pointer_eq, hlast]
    obtain ⟨result, hr, step, hc⟩ := machineSteps_not_iteration tail oracle middle cap
      low.pc_eq low.halted_eq low.one_eq low.tag_eq low.zero_eq
      (by rw [low.count_eq]; omega) (by rw [low.count_eq]; omega)
      (by rw [low.input_pointer_eq]; omega) (by rw [low.output_pointer_eq]; omega)
      (by rw [low.output_pointer_eq]; omega) (by rw [low.pointer_eq]; omega)
      (by rw [low.pointer_eq]; omega) (by rw [low.wire_eq]; omega)
      (by rw [hload]; exact hvalues (Fin.last B))
    refine ⟨result, ?_, low.succ step hG hO hOG hlast, ?_⟩
    · rw [Nat.mul_succ, machineSteps_add, hmRun, Option.bind_some]
      exact hr
    · calc
        result.elapsed ≤ middle.elapsed+400*wordLength cap := hc
        _ ≤ (s.elapsed+400*B*wordLength cap)+400*wordLength cap := Nat.add_le_add_right hmCost _
        _ = s.elapsed+400*(B+1)*wordLength cap := by ring

structure NotLoopPost (before after : MachineState) (B L O G n : ℕ)
    (inputs : Fin B → ℕ) : Prop where
  pc_eq : after.pc = 17
  halted_eq : after.halted = false
  input_pointer_eq : after.memory 4 = L+B
  output_pointer_eq : after.memory 5 = O+B
  count_eq : after.memory 6 = 0
  wire_eq : after.memory 8 = n+B
  pointer_eq : after.memory 12 = G+3*B
  one_eq : after.memory 14 = 1
  tag_eq : after.memory 9 = 1
  zero_eq : after.memory 11 = 0
  records_eq : ∀ i (hi : i < (notWordRecords B inputs).length),
    after.memory (G+i) = (notWordRecords B inputs)[i]
  outputs_eq : ∀ i : Fin B, after.memory (O+i.val) = n+i.val
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ∉ notScratch → (i < G ∨ G+3*B ≤ i) →
    (i < O ∨ O+B ≤ i) → after.memory i = before.memory i

/-- Real initialization and zero exit surround the complete forward word loop. -/
theorem machineSteps_not_loop (tail : Program) (oracle : Oracle)
    (B L O G n cap : ℕ) (inputs : Fin B → ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h4 : s.memory 4 = L) (h5 : s.memory 5 = O) (h6 : s.memory 6 = B)
    (h8 : s.memory 8 = n) (h12 : s.memory 12 = G)
    (hL : 32 ≤ L) (hO : 32 ≤ O) (hG : 32 ≤ G)
    (hLG : L+B ≤ G) (hOG : O+B ≤ G) (hOL : O+B ≤ L ∨ L+B ≤ O)
    (hGC : G+3*B ≤ cap) (hnC : n+B ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val) = inputs i)
    (hvalues : ∀ i, inputs i ≤ cap) :
    ∃ result, machineSteps (notMachinePrefix++tail) oracle (14*B+4) s = some result ∧
      NotLoopPost s result B L O G n inputs ∧
      result.elapsed ≤ s.elapsed+400*B*wordLength cap+46 := by
  let start := notInitResult s
  have hinit := machineSteps_not_init tail oracle s hpc hh
  have hstart (i : Fin B) : start.memory (L+i.val) = inputs i := by
    simpa [start, notInitResult, MachineState.write, show L+i.val ≠ 14 by omega,
      show L+i.val ≠ 9 by omega, show L+i.val ≠ 11 by omega] using hinputs i
  obtain ⟨middle, hmRun, post, hmCost⟩ := machineSteps_not_partial tail oracle B 0 L O G n cap inputs start
    rfl hh rfl rfl rfl
    (by simpa [start, notInitResult, MachineState.write] using h4)
    (by simpa [start, notInitResult, MachineState.write] using h5)
    (by simpa [start, notInitResult, MachineState.write] using h6)
    (by simpa [start, notInitResult, MachineState.write] using h8)
    (by simpa [start, notInitResult, MachineState.write] using h12)
    hL hO hG hLG hOG hOL hGC hnC (by omega) hstart hvalues
  let result := {middle with pc := 17, elapsed := middle.elapsed+16}
  have hexit := machineSteps_not_zero tail oracle middle post.pc_eq post.halted_eq post.count_eq
  refine ⟨result, ?_, ?_, ?_⟩
  · have hfuel : 14*B+4 = 3+(14*B+1) := by omega
    rw [hfuel, machineSteps_add, hinit, Option.bind_some, machineSteps_add, hmRun, Option.bind_some]
    exact hexit
  · refine ⟨rfl, post.halted_eq, post.input_pointer_eq, post.output_pointer_eq, post.count_eq,
      post.wire_eq, post.pointer_eq, post.one_eq, post.tag_eq, post.zero_eq,
      post.records_eq, post.outputs_eq, post.input_eq, post.answer_eq, post.output_eq,
      post.query_eq, post.history_eq, ?_⟩
    intro i hi hrec hout
    change middle.memory i = _
    rw [post.memory_eq i hi hrec hout]
    simp only [notScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    rcases hi with ⟨_,_,_,_,h9,_,h11,_,h14⟩
    simp [start, notInitResult, MachineState.write, h9, h11, h14]
  · change middle.elapsed+16 ≤ _
    change middle.elapsed ≤ s.elapsed+30+400*B*wordLength cap at hmCost
    omega

/-- The actual generated suffix and all output references are those of the typed source circuit. -/
theorem machineSteps_not_loop_splice (tail : Program) (oracle : Oracle) {m n : ℕ}
    (base : GateChain m n) (B L O G cap : ℕ) (wiring : Fin B → Fin n) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h4 : s.memory 4 = L) (h5 : s.memory 5 = O) (h6 : s.memory 6 = B)
    (h8 : s.memory 8 = n) (h12 : s.memory 12 = G)
    (hL : 32 ≤ L) (hO : 32 ≤ O) (hG : 32 ≤ G)
    (hLG : L+B ≤ G) (hOG : O+B ≤ G) (hOL : O+B ≤ L ∨ L+B ≤ O)
    (hGC : G+3*B ≤ cap) (hnC : n+B ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val) = (wiring i).val) :
    ∃ result, machineSteps (notMachinePrefix++tail) oracle (14*B+4) s = some result ∧
      NotLoopPost s result B L O G n (fun i => (wiring i).val) ∧
      result.elapsed ≤ s.elapsed+400*B*wordLength cap+46 ∧
      (∀ i, i < 3*B → ((base.splice (BooleanCircuit.bitwiseNot B).chain wiring).1.ramWords)[base.ramWords.length+i]? =
        some (result.memory (G+i))) ∧
      (∀ i : Fin B, result.memory (O+i.val) = ((base.splice (BooleanCircuit.bitwiseNot B).chain wiring).2
        ((BooleanCircuit.bitwiseNot B).outputs i)).val) := by
  have hv (i : Fin B) : (wiring i).val ≤ cap := by have h := (wiring i).isLt; omega
  obtain ⟨result, he, hp, hc⟩ := machineSteps_not_loop tail oracle B L O G n cap
    (fun i => (wiring i).val) s hpc hh h4 h5 h6 h8 h12 hL hO hG hLG hOG hOL hGC hnC hinputs hv
  refine ⟨result, he, hp, hc, ?_, ?_⟩
  · intro i hi
    rw [GateChain.splice_bitwiseNot_ramWords]
    change (base.ramWords++notWordRecords B (fun j => (wiring j).val))[base.ramWords.length+i]? = _
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    have hib : i < (notWordRecords B (fun j => (wiring j).val)).length := by
      simpa only [notWordRecords_length] using hi
    rw [List.getElem?_eq_getElem hib, hp.records_eq i hib]
  · intro i
    rw [hp.outputs_eq, GateChain.splice_bitwiseNot_output]

end Autoformalization.ReLUQuadrature
