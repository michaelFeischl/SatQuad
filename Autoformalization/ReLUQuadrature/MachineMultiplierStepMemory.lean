module

public import Autoformalization.ReLUQuadrature.MachineMultiplierStepSteps
public import Autoformalization.ReLUQuadrature.MachineShiftWord

/-! Exact new records and caller frame for one conditional source multiplier digit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- One shared false gate, then only the source's conditional raw ripple records. -/
def multiplierRecordWords (bit : Bool) (B v : ℕ) (inputs previous : Fin B → ℕ) : List ℕ :=
  [0,0,0]++if bit then rippleWordRecords B (v+1) inputs (shiftedWireIndex v previous) v else []

theorem multiplierRecordWords_length (bit : Bool) (B v : ℕ) (inputs previous : Fin B → ℕ) :
    (multiplierRecordWords bit B v inputs previous).length=3+(if bit then 48*B else 0) := by
  cases bit <;> simp [multiplierRecordWords,rippleWordRecords_length]; omega

theorem multiplierRecordWords_zero (bit : Bool) (v : ℕ) (inputs previous : Fin 0 → ℕ) :
    multiplierRecordWords bit 0 v inputs previous=[0,0,0] := by
  cases bit <;> simp [multiplierRecordWords,rippleWordRecords,rippleRecordList]

theorem not_mem_multiplierScratch_shift (i : ℕ) (hi : i∉multiplierScratch) : i∉shiftWordScratch := by
  simp only [multiplierScratch,shiftWordScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
  tauto

theorem multiplier_metadata_indices (i : ℕ) (hi : i∈[19,20,30]) : i∉multiplierScratch ∧ i<32 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl <;> constructor <;> decide

structure MultiplierStepPost (before after : MachineState) (bit : Bool) (B L T O G v : ℕ)
    (inputs previous : Fin B → ℕ) : Prop where
  pc_eq : after.pc=227
  halted_eq : after.halted=false
  wire_eq : after.memory 8=v+1+(if bit then 16*B else 0)
  pointer_eq : after.memory 12=G+3+(if bit then 48*B else 0)
  current_pointer_eq : after.memory 23=if bit then O else T
  spare_pointer_eq : after.memory 31=if bit then T else O
  records_eq : ∀ i (hi : i<(multiplierRecordWords bit B v inputs previous).length),
    after.memory (G+i)=(multiplierRecordWords bit B v inputs previous)[i]
  outputs_eq : ∀ i : Fin B, after.memory ((if bit then O else T)+i.val)=
    if bit then v+1+16*(B-1-i.val)+13 else shiftedWireIndex v previous i
  input_table_eq : ∀ i : Fin B, after.memory (L+i.val)=inputs i
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  metadata_eq : ∀ i∈[19,20,30], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉multiplierScratch → (i<G ∨ G+3+(if bit then 48*B else 0) ≤ i) →
    (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) → after.memory i=before.memory i

/-- Width-zero still creates one actual source false gate, in either branch. -/
theorem MultiplierStepPost.zero_records {s t : MachineState} {bit : Bool} {L T O G v : ℕ}
    {inputs previous : Fin 0 → ℕ} (h : MultiplierStepPost s t bit 0 L T O G v inputs previous)
    (i : Fin 3) : t.memory (G+i.val)=0 := by
  have hr := h.records_eq i.val (by simp [multiplierRecordWords_length])
  simp only [multiplierRecordWords_zero] at hr
  fin_cases i <;> exact hr

end Autoformalization.ReLUQuadrature
