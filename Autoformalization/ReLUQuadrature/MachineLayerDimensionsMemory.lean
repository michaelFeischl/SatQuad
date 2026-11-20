module

public import Autoformalization.ReLUQuadrature.MachineLayerDimensionsSteps

/-! Full register frames and the actual exit contract of the layer-address producer. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def layerDimensionsScratch : List ℕ := [1,2,3,4,9,10,11,13,14,15,16,17,18,19]

theorem layerDimensionsSetup_memory (s : MachineState) (P tag n m a : ℕ)
    (ha : a ∉ [0,1,9,10,11,13,16,17,18]) :
    (layerDimensionsSetupResult s P tag n m).memory a=s.memory a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  rcases ha with ⟨h0,h1,h9,h10,h11,h13,h16,h17,h18⟩
  simp [layerDimensionsSetupResult,MachineState.write,h0,h1,h9,h10,h11,h13,h16,h17,h18]

theorem layerDimensionsFinish_memory (s : MachineState) (a : ℕ) (ha : a ∉ [0,14,15,19]) :
    (layerDimensionsFinishResult s).memory a=s.memory a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  rcases ha with ⟨h0,h14,h15,h19⟩
  simp [layerDimensionsFinishResult,MachineState.write,h0,h14,h15,h19]

theorem not_mem_layerDimensionsScratch (a : ℕ) (ha : 20≤a) : a ∉ layerDimensionsScratch := by
  simp only [layerDimensionsScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

/-- Actual results only: every field is produced by the finite instruction prefix. -/
structure LayerDimensionsPost (before after : MachineState) (P tag n m : ℕ) : Prop where
  pc_eq : after.pc=24
  halted_eq : after.halted=false
  tag_eq : after.memory 9=tag
  input_width_eq : after.memory 10=n
  output_width_eq : after.memory 11=m
  weights_eq : after.memory 13=P+3
  bias_eq : after.memory 14=P+3+2*(n*m)
  next_eq : after.memory 15=P+3+2*(n*m)+2*m
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a ∉ layerDimensionsScratch → after.memory a=before.memory a

end Autoformalization.ReLUQuadrature
