module

public import Autoformalization.ReLUQuadrature.MachineReluBatchSteps

/-! Literal register frames of the forward ReLU-batch controls. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def reluBatchScratch : List ℕ := 13::15::22::23::reluMaskScratch

theorem not_mem_reluBatchScratch (a : ℕ) (ha : 32≤a) : a∉reluBatchScratch := by
  simp only [reluBatchScratch,reluMaskScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem reluBatchPrepare_memory (s : MachineState) (a : ℕ)
    (h4 : a≠4) (h5 : a≠5) (h6 : a≠6) (h7 : a≠7) :
    (reluBatchPrepareResult s).memory a=s.memory a := by
  simp [reluBatchPrepareResult,MachineState.write,h4,h5,h6,h7]

theorem reluBatchFooter_memory (s : MachineState) (a : ℕ)
    (h13 : a≠13) (h15 : a≠15) (h23 : a≠23) :
    (reluBatchFooterResult s).memory a=s.memory a := by
  simp [reluBatchFooterResult,MachineState.write,h13,h15,h23]

/-- A single executed positive-width word advances only its actual loop pointers. -/
structure ReluBatchIterationPost (before after : MachineState) (B remaining L O T G N : ℕ)
    (inputs : Fin B → ℕ) : Prop where
  pc_eq : after.pc=2
  halted_eq : after.halted=false
  remaining_eq : after.memory 13=remaining
  input_pointer_eq : after.memory 15=L+B
  output_pointer_eq : after.memory 23=O+B
  width_eq : after.memory 20=B
  one_eq : after.memory 22=1
  mask_pointer_eq : after.memory 30=T
  wire_eq : after.memory 8=N+B+1
  gate_pointer_eq : after.memory 12=G+3*(B+1)
  records_eq : ∀ i (hi : i < (reluMaskWordRecords B N inputs).length),
    after.memory (G+i)=(reluMaskWordRecords B N inputs)[i]
  outputs_eq : ∀ i : Fin B, after.memory (O+i.val)=N+1+i.val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a∉reluBatchScratch → (a < G ∨ G+3*(B+1) ≤ a) →
    (a < O ∨ O+B ≤ a) → (a < T ∨ T+B ≤ a) → after.memory a=before.memory a

end Autoformalization.ReLUQuadrature
