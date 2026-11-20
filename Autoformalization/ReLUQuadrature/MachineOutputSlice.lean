module

public import Autoformalization.ReLUQuadrature.MachineOutputSliceSteps
public import Autoformalization.ReLUQuadrature.OutputSliceRecords

/-! Exact output references from the actual metadata-driven final source slice. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem outputSliceResult_memory (s : MachineState) (E f q B O a : ℕ)
    (h4 : a≠4) (h5 : a≠5) (h18 : a≠18) :
    (outputSliceResult s E f q B O).memory a=s.memory a := by
  simp only [outputSliceResult,MachineState.write,h4,h5,h18,↓reduceIte]

theorem outputSliceCost_le (E f q B O cap : ℕ) (hE : E+9 ≤ cap)
    (hB : B ≤ cap) (hq : q+f ≤ B) (hO : O ≤ cap) :
    outputSliceCost E f q B O ≤ 200*wordLength cap := by
  have W := wordLength_pos cap
  have wE := wordLength_mono (show E ≤ cap by omega)
  have wE3 := wordLength_mono (show E+3 ≤ cap by omega)
  have wE9 := wordLength_mono hE
  have wf := wordLength_mono (show f ≤ cap by omega)
  have wq := wordLength_mono (show q ≤ cap by omega)
  have wB := wordLength_mono hB
  have wqf := wordLength_mono (show q+f ≤ cap by omega)
  have wO := wordLength_mono hO
  have wdelta := wordLength_mono (show B-(q+f) ≤ cap by omega)
  unfold outputSliceCost
  omega

/-- The real nine instructions select the source slice in the original full-word table. -/
theorem machineSteps_outputSlice_source {m B : ℕ} (c : BooleanCircuit m B)
    (tail : Program) (o : Oracle) (s : MachineState) (E f q O N k cap : ℕ)
    (wiring : Fin m → ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=E) (h17 : s.memory 17=q) (h20 : s.memory 20=B)
    (hE : 32 ≤ E) (hO : 32 ≤ O) (hf : s.memory (E+3)=f) (houtput : s.memory (E+9)=O)
    (hq : q+f ≤ B) (hk : k ≤ q+f) (hEC : E+9 ≤ cap) (hOC : O+B ≤ cap)
    (hmem : ∀ i : Fin B, s.memory (O+i.val)=spliceWireIndex m N wiring (c.outputs i).val) :
    ∃ result, machineSteps (outputSlicePrefix++tail) o 9 s=some result ∧
      result.pc=9 ∧ result.halted=false ∧ result.memory 18=O+(B-(q+f)) ∧
      (∀ i : Fin k, result.memory (result.memory 18+i.val)=
        spliceWireIndex m N wiring
          (((BooleanCircuit.slice B k (q+f-k) (by omega)).compose c).outputs i).val) ∧
      (∀ a, a≠4 → a≠5 → a≠18 → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+200*wordLength cap := by
  let result := outputSliceResult s E f q B O
  have h18 : result.memory 18=O+(B-(q+f)) := rfl
  refine ⟨result,machineSteps_outputSlice tail o s E f q B O hp hh h0 h17 h20 hE hf houtput,
    rfl,hh,h18,?_,outputSliceResult_memory s E f q B O,rfl,rfl,rfl,rfl,rfl,?_⟩
  · intro i
    rw [h18,outputSliceResult_memory s E f q B O _ (by omega) (by omega) (by omega)]
    exact BooleanCircuit.slice_compose_output_memory c k (q+f) hk hq N O wiring s.memory hmem i
  · exact Nat.add_le_add_left (outputSliceCost_le E f q B O cap hEC (by omega) hq (by omega)) s.elapsed

end Autoformalization.ReLUQuadrature
