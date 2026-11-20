module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsLoop

/-! Actual zero-count branch and restoration of the neuron's original caller ports. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def neuronTermsLoopBody : Program := neuronTermsProductSetup++relocateProgram 127 signedMultiplierPrefix++
  neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix++neuronTermsFooter

theorem neuronTermsLoopBody_length : neuronTermsLoopBody.length=614 := by
  simp [neuronTermsLoopBody,neuronTermsProductSetup_length,signedMultiplierPrefix_length,
    neuronTermsCopySetup_length,copyWordsPrefix,neuronTermsFooter_length]

theorem neuronTermsPrefix_phases : neuronTermsPrefix=
    neuronTermsBeforeLoop++neuronTermsLoopTest++neuronTermsLoopBody++neuronTermsRestore := by
  simp only [neuronTermsPrefix,neuronTermsBeforeRestore,neuronTermsBeforeFooter,neuronTermsBeforeCopy,
    neuronTermsBeforeProduct,neuronTermsLoopBody,List.append_assoc]

structure NeuronTermsRestorePost (before after : MachineState) (E : ℕ) : Prop where
  pc_eq : after.pc=744
  halted_eq : after.halted=false
  ports_eq : ∀ pair∈neuronTermsRestorePairs, after.memory pair.1=before.memory (E+pair.2)
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i ∨ i=8 ∨ i=12 ∨ i=20) → after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev

/-- The loop's empty case takes the real branch and executes all eight three-command restores. -/
theorem machineSteps_neuronTerms_exit (tail : Program) (o : Oracle) (s : MachineState) (E cap : ℕ)
    (hp : s.pc=102) (hh : s.halted=false) (hE : s.memory 0=E) (hzero : s.memory (E+43)=0)
    (hEbase : 32 ≤ E) (hEC : E+50 ≤ cap)
    (hvalues : ∀ pair∈neuronTermsRestorePairs, s.memory (E+pair.2) ≤ cap) :
    ∃ result, machineSteps (neuronTermsPrefix++tail) o 28 s=some result ∧
      NeuronTermsRestorePost s result E ∧ result.elapsed ≤ s.elapsed+1500*wordLength cap := by
  let tested := neuronTermsTestResult s
  have tm (i : ℕ) (h13 : i≠13) (h16 : i≠16) : tested.memory i=s.memory i := by
    simp only [tested,neuronTermsTestResult,MachineState.write,h13,h16,↓reduceIte]
  have t0 : tested.memory 0=E := (tm 0 (by decide) (by decide)).trans hE
  have tpc : tested.pc=720 := by simp [tested,neuronTermsTestResult,hE,hzero]
  have ht := machineSteps_neuronTerms_test neuronTermsBeforeLoop
    (neuronTermsLoopBody++neuronTermsRestore++tail) o s neuronTermsBeforeLoop_length hp hh (by omega)
  let pre := neuronTermsBeforeLoop++neuronTermsLoopTest++neuronTermsLoopBody
  have preLength : pre.length=720 := by
    simp [pre,neuronTermsBeforeLoop_length,neuronTermsLoopTest_length,neuronTermsLoopBody_length]
  have pairBounds (pair : ℕ × ℕ) (hpair : pair∈neuronTermsRestorePairs) : pair.2 ≤ 50 := by
    simp only [neuronTermsRestorePairs,List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨result,hr,rpc,rh,rm,ri,ra,ro,rq,rhist,rcost⟩ := machineSteps_neuronLoads pre tail o tested
    neuronTermsRestorePairs 720 cap preLength tpc hh (by omega) (by decide)
    (by
      intro pair hpair
      obtain ⟨h32,h0,_⟩ := neuronTermsRestorePairs_valid pair hpair
      refine ⟨h32,h0,?_,?_⟩
      · rw [t0]; have h:=pairBounds pair hpair; omega
      · rw [t0,tm _ (by omega) (by omega)]; exact hvalues pair hpair)
  refine ⟨result,?_,?_,?_⟩
  · change machineSteps _ o (4+24) s=_
    have hn : 3*neuronTermsRestorePairs.length=24 := rfl
    rw [hn,← neuronTermsRestore_eq] at hr
    simp only [neuronTermsPrefix_phases,pre,List.append_assoc] at ht hr ⊢
    rw [machineSteps_add,ht,Option.bind_some]
    exact hr
  · refine ⟨?_,rh,?_,?_,ri,ra,ro,rq,rhist⟩
    · simpa [neuronTermsRestorePairs] using rpc
    · intro pair hpair
      rw [rm,neuronLoadsMemory_get tested.memory neuronTermsRestorePairs (by omega)
        neuronTermsRestorePairs_valid neuronTermsRestorePairs_distinct pair hpair,t0]
      exact tm _ (by omega) (by omega)
    · intro i hi
      rw [rm,neuronLoadsMemory_outside tested.memory neuronTermsRestorePairs i (by omega)
        (by
          intro pair hpair
          simp only [neuronTermsRestorePairs,List.mem_cons,List.not_mem_nil,or_false] at hpair
          rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
      exact tm i (by omega) (by omega)
  · have hW := wordLength_pos cap
    have h0 := wordLength_mono (show E ≤ cap by omega)
    have h43 := wordLength_mono (show E+43 ≤ cap by omega)
    have hc : neuronTermsTestCost s ≤ 123*wordLength cap := by
      rw [neuronTermsTestCost,hE,hzero,show wordLength 0=1 from rfl]; omega
    change result.elapsed ≤ s.elapsed+neuronTermsTestCost s+150*8*wordLength cap at rcost
    omega

end Autoformalization.ReLUQuadrature
