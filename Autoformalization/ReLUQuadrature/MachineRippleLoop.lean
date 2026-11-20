module

public import Autoformalization.ReLUQuadrature.MachineRippleLoopMemory

/-! Actual whole-width execution of the fixed ripple circuit generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Appending the actual MSB iteration completes the lower-word memory invariant. -/
theorem RipplePartialPost.succ {s middle result : MachineState} {B extra L R O G n carry : ℕ}
    {left right : Fin (B + 1) → ℕ}
    (low : RipplePartialPost s middle B (extra + 1) (L + 1) (R + 1) (O + 1) G n
      (fun i => left i.succ) (fun i => right i.succ) carry)
    (step : RippleIterationPost middle result)
    (hG : 32 ≤ G) (hO : 32 ≤ O) (hOG : O + (B + 1) ≤ G)
    (hL : middle.memory L = left 0) (hR : middle.memory R = right 0) :
    RipplePartialPost s result (B + 1) extra L R O G n left right carry := by
  have hwords := rippleIterationWords_of_controls middle B n L R (left 0) (right 0) carry
    low.left_eq low.right_eq low.wire_eq low.carry_eq hL hR
  have hconcat : rippleWordRecords (B + 1) n left right carry =
      rippleWordRecords B n (fun i => left i.succ) (fun i => right i.succ) carry ++ rippleIterationWords middle := by
    rw [rippleWordRecords_succ, hwords]
  have hsum : middle.memory 6 - 1 = O := by rw [low.sum_pointer_eq]; omega
  have hheap : 32 ≤ middle.memory 12 := by rw [low.pointer_eq]; omega
  have hdisjoint : middle.memory 6 - 1 < middle.memory 12 ∨ middle.memory 12 + 48 ≤ middle.memory 6 - 1 := by
    rw [hsum, low.pointer_eq]
    left
    omega
  refine ⟨step.pc_eq, step.halted_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, step.decrement_eq,
    ?_, ?_, step.input_eq.trans low.input_eq, step.answer_eq.trans low.answer_eq,
    step.output_eq.trans low.output_eq, step.query_eq.trans low.query_eq,
    step.history_eq.trans low.history_eq, ?_⟩
  · rw [step.left_eq, low.left_eq, Nat.add_sub_cancel]
  · rw [step.right_eq, low.right_eq, Nat.add_sub_cancel]
  · rw [step.sum_pointer_eq, low.sum_pointer_eq, Nat.add_sub_cancel]
  · rw [step.count_eq, low.count_eq, Nat.add_sub_cancel]
  · rw [step.wire_eq, low.wire_eq]; omega
  · rw [step.pointer_eq, low.pointer_eq]; omega
  · rw [step.carry_eq, low.wire_eq, rippleCarryIndex_succ]
  · intro i hi
    simp only [hconcat] at hi ⊢
    by_cases hlow : i < (rippleWordRecords B n (fun j => left j.succ) (fun j => right j.succ) carry).length
    · rw [List.getElem_append_left hlow]
      have hilow : i < 48 * B := by simpa only [rippleWordRecords_length] using hlow
      rw [step.memory_outside (G + i) (not_mem_rippleLoopScratch _ (by omega))
        (by rw [hsum]; omega) (by rw [low.pointer_eq]; left; omega)]
      exact low.records_eq i hlow
    · rw [List.getElem_append_right (by omega)]
      have hi48 : i - 48 * B < (rippleIterationWords middle).length := by
        simp only [List.length_append, rippleWordRecords_length, rippleIterationWords_length] at hi hlow ⊢
        omega
      have he := step.heap hheap hdisjoint ⟨i - 48 * B, hi48⟩
      simp only [low.pointer_eq, rippleWordRecords_length] at he ⊢
      have hile : 48 * B ≤ i := by simpa only [rippleWordRecords_length] using Nat.le_of_not_gt hlow
      have haddr : G + 48 * B + (i - 48 * B) = G + i := by omega
      rw [haddr] at he
      exact he
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hn := not_mem_rippleLoopScratch O hO
      have he := step.memory_eq O (not_mem_rippleScratch_of_loop hn)
      simp only [rippleIterationMemory, hsum, ↓reduceIte, low.wire_eq] at he
      simpa using he
    · have hj := j.isLt
      rw [step.memory_outside (O + j.succ.val) (not_mem_rippleLoopScratch _ (by omega))
        (by rw [hsum]; simp only [Fin.val_succ]; omega)
        (by rw [low.pointer_eq]; left; simp only [Fin.val_succ]; omega)]
      simp only [Fin.val_succ]
      have haddr : O + (j.val + 1) = O + 1 + j.val := by omega
      have hindex : B + 1 - 1 - (j.val + 1) = B - 1 - j.val := by omega
      rw [haddr, hindex]
      exact low.sums_eq j
  · intro i hi hrec hout
    rw [step.memory_outside i hi (by rw [hsum]; omega)
      (by rw [low.pointer_eq]; omega)]
    exact low.memory_eq i hi (by omega) (by omega)

theorem rippleCarryIndex_le (B n carry cap : ℕ) (hn : n + 16 * B ≤ cap) (hc : carry ≤ cap) :
    rippleCarryIndex B n carry ≤ cap := by
  unfold rippleCarryIndex
  split <;> omega

/-- Execute exactly B real cells, leaving an arbitrary extra count pending at pc1. -/
theorem machineSteps_ripple_partial (tail : Program) (oracle : Oracle) (B extra L R O G n cap : ℕ)
    (left right : Fin B → ℕ) (carry : ℕ) (s : MachineState)
    (hpc : s.pc = 1) (hrun : s.halted = false) (hone : s.memory 22 = 1)
    (h4 : s.memory 4 = L + B) (h5 : s.memory 5 = R + B) (h6 : s.memory 6 = O + B)
    (h7 : s.memory 7 = B + extra) (h8 : s.memory 8 = n) (h12 : s.memory 12 = G) (h21 : s.memory 21 = carry)
    (hL : 32 ≤ L) (hR : 32 ≤ R) (hO : 32 ≤ O) (hG : 32 ≤ G)
    (hLG : L + B ≤ G) (hRG : R + B ≤ G) (hOG : O + B ≤ G)
    (hOL : O + B ≤ L ∨ L + B ≤ O) (hOR : O + B ≤ R ∨ R + B ≤ O)
    (hGC : G + 48 * B ≤ cap) (hnC : n + 16 * B ≤ cap) (hcountC : B + extra ≤ cap)
    (hleft : ∀ i : Fin B, s.memory (L + i.val) = left i)
    (hright : ∀ i : Fin B, s.memory (R + i.val) = right i)
    (hleftC : ∀ i, left i ≤ cap) (hrightC : ∀ i, right i ≤ cap) (hcarryC : carry ≤ cap) :
    ∃ result, machineSteps (rippleMachinePrefix ++ tail) oracle (194 * B) s = some result ∧
      RipplePartialPost s result B extra L R O G n left right carry ∧
      result.elapsed ≤ s.elapsed + 20000 * B * wordLength cap := by
  induction B generalizing extra L R O s with
  | zero =>
    refine ⟨s, rfl, ?_, by simp⟩
    refine ⟨hpc, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hone, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simpa using h4
    · simpa using h5
    · simpa using h6
    · simpa using h7
    · simpa using h8
    · simpa using h12
    · simpa using h21
    · intro i hi
      simp only [rippleWordRecords_length, Nat.mul_zero, Nat.not_lt_zero] at hi
    · intro i; exact Fin.elim0 i
    · intros; rfl
  | succ B ih =>
    obtain ⟨middle, hmRun, low, hmCost⟩ := ih (extra + 1) (L + 1) (R + 1) (O + 1)
      (fun i => left i.succ) (fun i => right i.succ) s hpc hrun hone
      (by omega) (by omega) (by omega) (by omega) h8 h12 h21
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro i; simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hleft i.succ)
      (by intro i; simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hright i.succ)
      (fun i => hleftC i.succ) (fun i => hrightC i.succ)
    have hheadL : middle.memory L = left 0 := by
      rw [low.memory_eq L (not_mem_rippleLoopScratch L hL) (Or.inl (by omega)) (by omega)]
      simpa using hleft 0
    have hheadR : middle.memory R = right 0 := by
      rw [low.memory_eq R (not_mem_rippleLoopScratch R hR) (Or.inl (by omega)) (by omega)]
      simpa using hright 0
    have hloadL : middle.memory (middle.memory 4 - 1) = left 0 := by
      rw [low.left_eq, Nat.add_sub_cancel, hheadL]
    have hloadR : middle.memory (middle.memory 5 - 1) = right 0 := by
      rw [low.right_eq, Nat.add_sub_cancel, hheadR]
    obtain ⟨result, hsRun, step, hsCost, _⟩ := machineSteps_ripple_iteration tail oracle middle cap
      low.pc_eq low.halted_eq low.decrement_eq
      (by rw [low.count_eq]; omega) (by rw [low.count_eq]; omega)
      (by rw [low.left_eq]; omega) (by rw [low.right_eq]; omega) (by rw [low.sum_pointer_eq]; omega)
      (by rw [low.pointer_eq]; omega) (by rw [low.pointer_eq]; omega) (by rw [low.wire_eq]; omega)
      (by rw [hloadL]; exact hleftC 0) (by rw [hloadR]; exact hrightC 0)
      (by rw [low.carry_eq]; exact rippleCarryIndex_le B n carry cap (by omega) hcarryC)
      (by rw [low.sum_pointer_eq, low.pointer_eq]; left; omega)
    refine ⟨result, ?_, low.succ step hG hO hOG hheadL hheadR, ?_⟩
    · rw [Nat.mul_succ, machineSteps_add, hmRun, Option.bind_some]
      exact hsRun
    · calc
        result.elapsed ≤ middle.elapsed + 20000 * wordLength cap := hsCost
        _ ≤ (s.elapsed + 20000 * B * wordLength cap) + 20000 * wordLength cap :=
          Nat.add_le_add_right hmCost _
        _ = s.elapsed + 20000 * (B + 1) * wordLength cap := by ring

/-- Actual initialization and empty-count exit surround the complete real cell loop. -/
theorem machineSteps_ripple_loop (tail : Program) (oracle : Oracle) (B L R O G n cap : ℕ)
    (left right : Fin B → ℕ) (carry : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hrun : s.halted = false)
    (h4 : s.memory 4 = L + B) (h5 : s.memory 5 = R + B) (h6 : s.memory 6 = O + B)
    (h7 : s.memory 7 = B) (h8 : s.memory 8 = n) (h12 : s.memory 12 = G) (h21 : s.memory 21 = carry)
    (hL : 32 ≤ L) (hR : 32 ≤ R) (hO : 32 ≤ O) (hG : 32 ≤ G)
    (hLG : L + B ≤ G) (hRG : R + B ≤ G) (hOG : O + B ≤ G)
    (hOL : O + B ≤ L ∨ L + B ≤ O) (hOR : O + B ≤ R ∨ R + B ≤ O)
    (hGC : G + 48 * B ≤ cap) (hnC : n + 16 * B ≤ cap)
    (hleft : ∀ i : Fin B, s.memory (L + i.val) = left i)
    (hright : ∀ i : Fin B, s.memory (R + i.val) = right i)
    (hleftC : ∀ i, left i ≤ cap) (hrightC : ∀ i, right i ≤ cap) (hcarryC : carry ≤ cap) :
    ∃ result, machineSteps (rippleMachinePrefix ++ tail) oracle (194 * B + 2) s = some result ∧
      RippleLoopPost s result B L R O G n left right carry ∧
      result.elapsed ≤ s.elapsed + 20000 * B * wordLength cap + 27 := by
  let start := { s.write 22 1 with pc := 1, elapsed := s.elapsed + 10 }
  have hinit : machineSteps (rippleMachinePrefix ++ tail) oracle 1 s = some start :=
    machineSteps_ripple_init tail oracle s hpc hrun
  have hstartL (i : Fin B) : start.memory (L + i.val) = left i := by
    have hn : L + i.val ≠ 22 := by omega
    simpa [start, MachineState.write, hn] using hleft i
  have hstartR (i : Fin B) : start.memory (R + i.val) = right i := by
    have hn : R + i.val ≠ 22 := by omega
    simpa [start, MachineState.write, hn] using hright i
  obtain ⟨middle, hmRun, post, hmCost⟩ := machineSteps_ripple_partial tail oracle B 0 L R O G n cap left right carry start
    rfl hrun rfl
    (by simpa [start, MachineState.write] using h4) (by simpa [start, MachineState.write] using h5)
    (by simpa [start, MachineState.write] using h6) (by simpa [start, MachineState.write] using h7)
    (by simpa [start, MachineState.write] using h8) (by simpa [start, MachineState.write] using h12)
    (by simpa [start, MachineState.write] using h21)
    hL hR hO hG hLG hRG hOG hOL hOR hGC hnC (by omega) hstartL hstartR hleftC hrightC hcarryC
  let result := { middle with pc := 195, elapsed := middle.elapsed + 17 }
  have hexit : machineSteps (rippleMachinePrefix ++ tail) oracle 1 middle = some result :=
    machineSteps_ripple_zero tail oracle middle post.pc_eq post.halted_eq post.count_eq
  refine ⟨result, ?_, ?_, ?_⟩
  · have hfuel : 194 * B + 2 = 1 + (194 * B + 1) := by omega
    rw [hfuel, machineSteps_add, hinit, Option.bind_some, machineSteps_add, hmRun, Option.bind_some]
    exact hexit
  · refine ⟨rfl, post.halted_eq, post.left_eq, post.right_eq, post.sum_pointer_eq, post.count_eq,
      post.wire_eq, post.pointer_eq, post.carry_eq, post.decrement_eq, post.records_eq, post.sums_eq,
      post.input_eq, post.answer_eq, post.output_eq, post.query_eq, post.history_eq, ?_⟩
    intro i hi hrec hout
    change middle.memory i = _
    rw [post.memory_eq i hi hrec hout]
    have hn : i ≠ 22 := by simpa [rippleLoopScratch] using (show i ≠ 22 ∧ i ∉ rippleScratch from by simpa [rippleLoopScratch] using hi).1
    simp [start, MachineState.write, hn]
  · change middle.elapsed + 17 ≤ s.elapsed + 20000 * B * wordLength cap + 27
    change middle.elapsed ≤ s.elapsed + 10 + 20000 * B * wordLength cap at hmCost
    omega

/-- Every generated RAM cell is the corresponding suffix cell of the actual typed source splice. -/
theorem RippleLoopPost.source_records {m n B L R O G : ℕ} (base : GateChain m n)
    (wiring : Fin (B + B + 1) → Fin n) {s result : MachineState}
    (h : RippleLoopPost s result B L R O G n
      (fun i => (wiring (BooleanCircuit.rippleLeftWire B i)).val)
      (fun i => (wiring (BooleanCircuit.rippleRightWire B i)).val)
      (wiring (Fin.last (B + B))).val) (i : ℕ) (hi : i < 48 * B) :
    ((base.splice (BooleanCircuit.rippleAdder B).chain wiring).1.ramWords)[base.ramWords.length + i]? =
      some (result.memory (G + i)) := by
  rw [GateChain.splice_rippleAdder_ramWords]
  change (base.ramWords ++ rippleWordRecords B n
    (fun j => (wiring (BooleanCircuit.rippleLeftWire B j)).val)
    (fun j => (wiring (BooleanCircuit.rippleRightWire B j)).val)
    (wiring (Fin.last (B + B))).val)[base.ramWords.length + i]? = _
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have hb : i < (rippleWordRecords B n
      (fun j => (wiring (BooleanCircuit.rippleLeftWire B j)).val)
      (fun j => (wiring (BooleanCircuit.rippleRightWire B j)).val)
      (wiring (Fin.last (B + B))).val).length := by simpa only [rippleWordRecords_length] using hi
  rw [List.getElem?_eq_getElem hb, h.records_eq i hb]

/-- All stored MSB-first sum references are the actual source output wires. -/
theorem RippleLoopPost.source_sums {m n B L R O G : ℕ} (base : GateChain m n)
    (wiring : Fin (B + B + 1) → Fin n) {s result : MachineState}
    (h : RippleLoopPost s result B L R O G n
      (fun i => (wiring (BooleanCircuit.rippleLeftWire B i)).val)
      (fun i => (wiring (BooleanCircuit.rippleRightWire B i)).val)
      (wiring (Fin.last (B + B))).val) (i : Fin B) :
    result.memory (O + i.val) = ((base.splice (BooleanCircuit.rippleAdder B).chain wiring).2
      ((BooleanCircuit.rippleAdder B).outputs i.castSucc)).val := by
  rw [h.sums_eq, GateChain.splice_wire_val, BooleanCircuit.rippleAdder_sum_index]

theorem RippleLoopPost.source_carry {m n B L R O G : ℕ} (base : GateChain m n)
    (wiring : Fin (B + B + 1) → Fin n) {s result : MachineState}
    (h : RippleLoopPost s result B L R O G n
      (fun i => (wiring (BooleanCircuit.rippleLeftWire B i)).val)
      (fun i => (wiring (BooleanCircuit.rippleRightWire B i)).val)
      (wiring (Fin.last (B + B))).val) :
    result.memory 21 = ((base.splice (BooleanCircuit.rippleAdder B).chain wiring).2
      ((BooleanCircuit.rippleAdder B).outputs (Fin.last B))).val := by
  rw [h.carry_eq, GateChain.splice_rippleAdder_carry]

/-- Complete actual generation of the existing ripple circuit for arbitrary typed source base and input wiring. -/
theorem machineSteps_ripple_loop_splice (tail : Program) (oracle : Oracle) {m n : ℕ}
    (base : GateChain m n) (B L R O G cap : ℕ) (wiring : Fin (B + B + 1) → Fin n) (s : MachineState)
    (hpc : s.pc = 0) (hrun : s.halted = false)
    (h4 : s.memory 4 = L + B) (h5 : s.memory 5 = R + B) (h6 : s.memory 6 = O + B)
    (h7 : s.memory 7 = B) (h8 : s.memory 8 = n) (h12 : s.memory 12 = G)
    (h21 : s.memory 21 = (wiring (Fin.last (B + B))).val)
    (hL : 32 ≤ L) (hR : 32 ≤ R) (hO : 32 ≤ O) (hG : 32 ≤ G)
    (hLG : L + B ≤ G) (hRG : R + B ≤ G) (hOG : O + B ≤ G)
    (hOL : O + B ≤ L ∨ L + B ≤ O) (hOR : O + B ≤ R ∨ R + B ≤ O)
    (hGC : G + 48 * B ≤ cap) (hnC : n + 16 * B ≤ cap)
    (hleft : ∀ i : Fin B, s.memory (L + i.val) = (wiring (BooleanCircuit.rippleLeftWire B i)).val)
    (hright : ∀ i : Fin B, s.memory (R + i.val) = (wiring (BooleanCircuit.rippleRightWire B i)).val) :
    ∃ result, machineSteps (rippleMachinePrefix ++ tail) oracle (194 * B + 2) s = some result ∧
      RippleLoopPost s result B L R O G n
        (fun i => (wiring (BooleanCircuit.rippleLeftWire B i)).val)
        (fun i => (wiring (BooleanCircuit.rippleRightWire B i)).val)
        (wiring (Fin.last (B + B))).val ∧
      result.elapsed ≤ s.elapsed + 20000 * B * wordLength cap + 27 ∧
      (∀ i, i < 48 * B → ((base.splice (BooleanCircuit.rippleAdder B).chain wiring).1.ramWords)[base.ramWords.length + i]? =
        some (result.memory (G + i))) ∧
      (∀ i : Fin B, result.memory (O + i.val) = ((base.splice (BooleanCircuit.rippleAdder B).chain wiring).2
        ((BooleanCircuit.rippleAdder B).outputs i.castSucc)).val) ∧
      result.memory 21 = ((base.splice (BooleanCircuit.rippleAdder B).chain wiring).2
        ((BooleanCircuit.rippleAdder B).outputs (Fin.last B))).val := by
  have hcap (j : Fin (B + B + 1)) : (wiring j).val ≤ cap := by
    have h := (wiring j).isLt
    omega
  obtain ⟨result, he, hp, hc⟩ := machineSteps_ripple_loop tail oracle B L R O G n cap
    (fun i => (wiring (BooleanCircuit.rippleLeftWire B i)).val)
    (fun i => (wiring (BooleanCircuit.rippleRightWire B i)).val)
    (wiring (Fin.last (B + B))).val s hpc hrun h4 h5 h6 h7 h8 h12 h21
    hL hR hO hG hLG hRG hOG hOL hOR hGC hnC hleft hright
    (fun i => hcap _) (fun i => hcap _) (hcap _)
  exact ⟨result, he, hp, hc, hp.source_records base wiring, hp.source_sums base wiring, hp.source_carry base wiring⟩

end Autoformalization.ReLUQuadrature
