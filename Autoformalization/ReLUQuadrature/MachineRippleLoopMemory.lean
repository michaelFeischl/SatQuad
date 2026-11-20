module

public import Autoformalization.ReLUQuadrature.MachineRippleStep
public import Autoformalization.ReLUQuadrature.RippleRecords

/-! Memory and source-record invariants for actual whole-word ripple generation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The full loop also initializes register22 before entering its body. -/
def rippleLoopScratch : List ℕ := 22 :: rippleScratch

theorem not_mem_rippleLoopScratch (i : ℕ) (hi : 32 ≤ i) : i ∉ rippleLoopScratch := by
  simp only [rippleLoopScratch, rippleScratch, List.mem_cons, List.not_mem_nil, or_false, not_or]
  omega

theorem not_mem_rippleScratch_of_loop {i : ℕ} (h : i ∉ rippleLoopScratch) : i ∉ rippleScratch := by
  exact (show i ≠ 22 ∧ i ∉ rippleScratch from by simpa [rippleLoopScratch] using h).2

/-- One actual iteration preserves any address outside its two writes and control registers. -/
theorem RippleIterationPost.memory_outside {s t : MachineState} (h : RippleIterationPost s t)
    (i : ℕ) (hi : i ∉ rippleLoopScratch) (hsum : i ≠ s.memory 6 - 1)
    (hrecords : i < s.memory 12 ∨ s.memory 12 + 48 ≤ i) : t.memory i = s.memory i := by
  rw [h.memory_eq i (not_mem_rippleScratch_of_loop hi)]
  simp only [rippleIterationMemory, hsum, ↓reduceIte]
  apply storeWordsMemory_outside s.memory (s.memory 12) (rippleIterationWords s) i
  simpa only [rippleIterationWords_length] using hrecords

/-- The literal source suffix words for a width-B ripple circuit under numeric input references. -/
def rippleWordRecords (B n : ℕ) (left right : Fin B → ℕ) (carry : ℕ) : List ℕ :=
  (rippleRecordList B n left right carry).flatMap GateRecord.words

@[simp] theorem rippleWordRecords_length (B n : ℕ) (left right : Fin B → ℕ) (carry : ℕ) :
    (rippleWordRecords B n left right carry).length = 48 * B :=
  rippleRecordList_words_length B n left right carry

theorem rippleWordRecords_succ (B n : ℕ) (left right : Fin (B + 1) → ℕ) (carry : ℕ) :
    rippleWordRecords (B + 1) n left right carry =
      rippleWordRecords B n (fun i => left i.succ) (fun i => right i.succ) carry ++
        (BooleanCircuit.fullAdder.chain.spliceRecords (n + 16 * B)
          ![left 0, right 0, rippleCarryIndex B n carry]).flatMap GateRecord.words := by
  simp only [rippleWordRecords, rippleRecordList, List.flatMap_append]

/-- Result of B iterations at pc1, possibly leaving extra work in the count register. -/
structure RipplePartialPost (before after : MachineState) (B extra L R O G n : ℕ)
    (left right : Fin B → ℕ) (carry : ℕ) : Prop where
  pc_eq : after.pc = 1
  halted_eq : after.halted = false
  left_eq : after.memory 4 = L
  right_eq : after.memory 5 = R
  sum_pointer_eq : after.memory 6 = O
  count_eq : after.memory 7 = extra
  wire_eq : after.memory 8 = n + 16 * B
  pointer_eq : after.memory 12 = G + 48 * B
  carry_eq : after.memory 21 = rippleCarryIndex B n carry
  decrement_eq : after.memory 22 = 1
  records_eq : ∀ i (hi : i < (rippleWordRecords B n left right carry).length),
    after.memory (G + i) = (rippleWordRecords B n left right carry)[i]
  sums_eq : ∀ i : Fin B, after.memory (O + i.val) = n + 16 * (B - 1 - i.val) + 13
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ∉ rippleLoopScratch → (i < G ∨ G + 48 * B ≤ i) →
    (i < O ∨ O + B ≤ i) → after.memory i = before.memory i

/-- Final observable whole-width result after the actual zero exit. -/
structure RippleLoopPost (before after : MachineState) (B L R O G n : ℕ)
    (left right : Fin B → ℕ) (carry : ℕ) : Prop where
  pc_eq : after.pc = 195
  halted_eq : after.halted = false
  left_eq : after.memory 4 = L
  right_eq : after.memory 5 = R
  sum_pointer_eq : after.memory 6 = O
  count_eq : after.memory 7 = 0
  wire_eq : after.memory 8 = n + 16 * B
  pointer_eq : after.memory 12 = G + 48 * B
  carry_eq : after.memory 21 = rippleCarryIndex B n carry
  decrement_eq : after.memory 22 = 1
  records_eq : ∀ i (hi : i < (rippleWordRecords B n left right carry).length),
    after.memory (G + i) = (rippleWordRecords B n left right carry)[i]
  sums_eq : ∀ i : Fin B, after.memory (O + i.val) = n + 16 * (B - 1 - i.val) + 13
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ∉ rippleLoopScratch → (i < G ∨ G + 48 * B ≤ i) →
    (i < O ∨ O + B ≤ i) → after.memory i = before.memory i

/-- The head-cell records are exactly what the real next iteration loads after the lower word. -/
theorem rippleIterationWords_of_controls (s : MachineState) (B n L R : ℕ)
    (left right carry : ℕ) (h4 : s.memory 4 = L + 1) (h5 : s.memory 5 = R + 1)
    (hw : s.memory 8 = n + 16 * B) (hc : s.memory 21 = rippleCarryIndex B n carry)
    (hl : s.memory L = left) (hr : s.memory R = right) :
    rippleIterationWords s = (BooleanCircuit.fullAdder.chain.spliceRecords (n + 16 * B)
      ![left, right, rippleCarryIndex B n carry]).flatMap GateRecord.words := by
  simp only [rippleIterationWords, h4, h5, hw, hc, Nat.add_sub_cancel, hl, hr]

end Autoformalization.ReLUQuadrature
