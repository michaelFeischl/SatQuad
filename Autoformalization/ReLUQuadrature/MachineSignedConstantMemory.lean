module

public import Autoformalization.ReLUQuadrature.MachineSignedConstantSteps

/-! Exact control-register frames for the literal shifted constant staging. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def signedConstantScratch : List ℕ := 21::constOneScratch

theorem not_mem_signedConstantScratch (i : ℕ) (hi : 32 ≤ i) : i∉signedConstantScratch := by
  simp only [signedConstantScratch,constOneScratch,constOneGateScratch,List.mem_cons,
    List.not_mem_nil,or_false,not_or]
  omega

theorem signedConstantInitResult_memory (s : MachineState) (i : ℕ) (hi : i∉signedConstantScratch) :
    (signedConstantInitResult s).memory i=s.memory i := by
  have h4 : i≠4 := by intro h; subst i; exact hi (by decide)
  have h5 : i≠5 := by intro h; subst i; exact hi (by decide)
  have h21 : i≠21 := by intro h; subst i; exact hi (by decide)
  simp [signedConstantInitResult,MachineState.write,h4,h5,h21]

theorem signedConstantFillResult_memory (s : MachineState) (i : ℕ) (hi : i∉signedConstantScratch) :
    (signedConstantFillResult s).memory i=s.memory i := by
  have h4 : i≠4 := by intro h; subst i; exact hi (by decide)
  have h5 : i≠5 := by intro h; subst i; exact hi (by decide)
  have h6 : i≠6 := by intro h; subst i; exact hi (by decide)
  simp [signedConstantFillResult,MachineState.write,h4,h5,h6]

theorem signedConstantBitResult_memory (s : MachineState) (i : ℕ) (hi : i∉signedConstantScratch) :
    (signedConstantBitResult s).memory i=s.memory i := by
  have h4 : i≠4 := by intro h; subst i; exact hi (by decide)
  have h5 : i≠5 := by intro h; subst i; exact hi (by decide)
  have h6 : i≠6 := by intro h; subst i; exact hi (by decide)
  have h17 : i≠17 := by intro h; subst i; exact hi (by decide)
  simp [signedConstantBitResult,MachineState.write,h4,h5,h6,h17]

theorem signedConstant_meta_indices (i : ℕ) (hi : i∈[20,22,23,24,25]) :
    i∉signedConstantScratch ∧ i<32 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide

theorem signedConstant_not_mem_const (i : ℕ) (hi : i∉signedConstantScratch) : i∉constOneScratch := by
  simp only [signedConstantScratch,List.mem_cons,not_or] at hi
  exact hi.2

theorem signedConstant_fill_frame (i : ℕ) (hi : i∉signedConstantScratch) : i < 4 ∨ 7 < i := by
  simp only [signedConstantScratch,constOneScratch,constOneGateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  omega

end Autoformalization.ReLUQuadrature
