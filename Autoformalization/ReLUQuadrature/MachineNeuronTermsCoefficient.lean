module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsIteration

/-! One complete actual forward coefficient iteration, including real saved-control updates. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure NeuronTermIterationPost {m N B : ℕ} (before after : MachineState)
    (base : GateChain m N) (wiring : Fin B → Fin N) (z : ℤ)
    (E count P L D T O NT NU A G : ℕ) : Prop where
  pc_eq : after.pc=102
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+(BooleanCircuit.signedMultiplier B z).gateCount
  pointer_eq : after.memory 12=G+3*(BooleanCircuit.signedMultiplier B z).gateCount
  count_eq : after.memory (E+43)=count-1
  parameter_eq : after.memory (E+44)=P+2
  input_pointer_eq : after.memory (E+45)=L+B
  destination_eq : after.memory (E+46)=D+B
  records_eq : ∀ i, i<3*(BooleanCircuit.signedMultiplier B z).gateCount →
    (base.splice (BooleanCircuit.signedMultiplier B z).chain wiring).1.ramWords[base.ramWords.length+i]?=
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory (D+i.val)=
    ((base.splice (BooleanCircuit.signedMultiplier B z).chain wiring).2
      ((BooleanCircuit.signedMultiplier B z).outputs i)).val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) → (i<E+43 ∨ E+47 ≤ i) →
    (i<D ∨ D+B ≤ i) → (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) →
    (i<NT ∨ NT+B ≤ i) → (i<NU ∨ NU+2*B ≤ i) →
    (i<A ∨ A+z.natAbs.bits.length ≤ i) →
    (i<G ∨ G+3*(BooleanCircuit.signedMultiplier B z).gateCount ≤ i) → after.memory i=before.memory i

theorem machineSteps_neuronTerms_coefficient (pre tail : Program) (o : Oracle) {m N B : ℕ}
    (base : GateChain m N) (wiring : Fin B → Fin N) (s : MachineState)
    (z : ℤ) (E count P L D T O NT NU A G cap : ℕ)
    (hlen : pre.length=102) (hp : s.pc=102) (hh : s.halted=false)
    (hE : s.memory 0=E) (hB : s.memory 20=B) (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hcount : s.memory (E+43)=count) (hpos : 0<count) (hcountC : count ≤ cap)
    (hP : s.memory (E+44)=P) (hL : s.memory (E+45)=L) (hD : s.memory (E+46)=D)
    (hT : s.memory (E+11)=T) (hO : s.memory (E+12)=O) (hNT : s.memory (E+13)=NT)
    (hNU : s.memory (E+14)=NU) (hA : s.memory (E+19)=A)
    (hsign : s.memory P=(decide (z<0)).toNat) (hmag : s.memory (P+1)=z.natAbs)
    (hEbase : 32 ≤ E) (hPbase : 32 ≤ P) (hPE : P+2 ≤ E) (hEL : E+64 ≤ L)
    (hLD : L+B ≤ D) (hDT : D+B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT)
    (hNTNU : NT+B ≤ NU) (hNUA : NU+2*B ≤ A) (hAG : A+z.natAbs.bits.length ≤ G)
    (hGC : G+3*(BooleanCircuit.signedMultiplier B z).gateCount ≤ cap)
    (hNC : N+(BooleanCircuit.signedMultiplier B z).gateCount ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps
        (pre++neuronTermsLoopTest++neuronTermsProductSetup++relocateProgram 127 signedMultiplierPrefix++
          neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix++neuronTermsFooter++tail) o
        (signedMultiplierFuel B z+7*B+59) s=some result ∧
      NeuronTermIterationPost s result base wiring z E count P L D T O NT NU A G ∧
      result.elapsed ≤ s.elapsed+3000*wordLength z.natAbs^2+
        200000*(B+1)*(z.natAbs.bits.length+1)*wordLength cap+
        21*signedMultiplierFuel B z+7000*(B+1)*wordLength cap := by
  let tested := neuronTermsTestResult s
  have tm (i : ℕ) (h13 : i≠13) (h16 : i≠16) : tested.memory i=s.memory i := by
    simp only [tested,neuronTermsTestResult,MachineState.write,h13,h16,↓reduceIte]
  have tpc : tested.pc=106 := by
    simp only [tested,neuronTermsTestResult,hE,hcount,show count≠0 by omega,↓reduceIte]
  let productTail := neuronTermsProductSetup++relocateProgram 127 signedMultiplierPrefix++
    neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix++neuronTermsFooter++tail
  have htest := machineSteps_neuronTerms_test pre productTail o s hlen hp hh (by omega)
  obtain ⟨u,hu,up,ucost⟩ := machineSteps_neuronTerms_product (pre++neuronTermsLoopTest)
    (neuronTermsFooter++tail) o base wiring tested z E P L D T O NT NU A G cap
    (by simp [hlen,neuronTermsLoopTest_length]) tpc hh
    ((tm 0 (by decide) (by decide)).trans hE) ((tm 20 (by decide) (by decide)).trans hB)
    ((tm 8 (by decide) (by decide)).trans hN) ((tm 12 (by decide) (by decide)).trans hG)
    ((tm (E+44) (by omega) (by omega)).trans hP) ((tm (E+45) (by omega) (by omega)).trans hL)
    ((tm (E+46) (by omega) (by omega)).trans hD) ((tm (E+11) (by omega) (by omega)).trans hT)
    ((tm (E+12) (by omega) (by omega)).trans hO) ((tm (E+13) (by omega) (by omega)).trans hNT)
    ((tm (E+14) (by omega) (by omega)).trans hNU) ((tm (E+19) (by omega) (by omega)).trans hA)
    ((tm P (by omega) (by omega)).trans hsign) ((tm (P+1) (by omega) (by omega)).trans hmag)
    hEbase hPbase hPE hEL hLD hDT hTO hONT hNTNU hNUA hAG hGC hNC
    (by intro i; exact (tm (L+i.val) (by omega) (by omega)).trans (hinputs i))
  have umeta (offset : ℕ) (hoff : offset<64) : u.memory (E+offset)=s.memory (E+offset) := by
    rw [up.memory_eq (E+offset) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact tm _ (by omega) (by omega)
  let result := neuronTermsFooterResult u
  have fm (i : ℕ) (hi : i=0 ∨ 32 ≤ i ∨ i=8 ∨ i=12 ∨ i=20)
      (hmeta : i<E+43 ∨ E+47 ≤ i) : result.memory i=u.memory i := by
    rw [neuronTermsFooterResult_memory u (by rw [up.base_eq]; exact hEbase),up.base_eq]
    simp only [show i≠E+46 by omega,show i≠16 by omega,show i≠E+45 by omega,
      show i≠13 by omega,show i≠E+44 by omega,show i≠22 by omega,show i≠E+43 by omega,↓reduceIte]
  let preFooter := pre++neuronTermsLoopTest++neuronTermsProductSetup++
    relocateProgram 127 signedMultiplierPrefix++neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix
  have preFooterLength : preFooter.length=693 := by
    simp [preFooter,hlen,neuronTermsLoopTest_length,neuronTermsProductSetup_length,
      signedMultiplierPrefix_length,neuronTermsCopySetup_length,copyWordsPrefix]
  have hf := machineSteps_neuronTerms_footer preFooter tail o u preFooterLength up.pc_eq up.halted_eq
    (by rw [up.base_eq]; exact hEbase)
  have fcost := neuronTermsFooterResult_cost u cap (by rw [up.base_eq]; exact hEbase)
    (by rw [up.base_eq]; omega)
    (by rw [up.base_eq,umeta 43 (by decide),hcount]; exact hcountC)
    (by rw [up.base_eq,umeta 44 (by decide),hP]; omega)
    (by rw [up.base_eq,umeta 45 (by decide),hL,up.width_eq]; omega)
    (by rw [up.copy_end_eq]; omega)
  refine ⟨result,?_,?_,?_⟩
  · rw [show signedMultiplierFuel B z+7*B+59=4+((signedMultiplierFuel B z+7*B+28)+27) by omega]
    simp only [productTail,preFooter,List.append_assoc] at htest hu hf ⊢
    rw [machineSteps_add,htest,Option.bind_some,machineSteps_add,hu,Option.bind_some]
    exact hf
  · refine ⟨rfl,up.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,up.input_eq,up.answer_eq,up.output_eq,
      up.query_eq,up.history_eq,?_⟩
    · exact (fm 0 (by simp) (Or.inl (by omega))).trans up.base_eq
    · exact (fm 20 (by simp) (Or.inl (by omega))).trans up.width_eq
    · exact (fm 8 (by simp) (Or.inl (by omega))).trans up.wire_eq
    · exact (fm 12 (by simp) (Or.inl (by omega))).trans up.pointer_eq
    · rw [neuronTermsFooterResult_memory u (by rw [up.base_eq]; exact hEbase),up.base_eq,
        umeta 43 (by decide),hcount]
      simp (disch := omega)
    · rw [neuronTermsFooterResult_memory u (by rw [up.base_eq]; exact hEbase),up.base_eq,
        umeta 44 (by decide),hP]
      simp (disch := omega)
    · rw [neuronTermsFooterResult_memory u (by rw [up.base_eq]; exact hEbase),up.base_eq,
        umeta 45 (by decide),hL,up.width_eq]
      simp (disch := omega)
    · rw [neuronTermsFooterResult_memory u (by rw [up.base_eq]; exact hEbase),up.base_eq,up.copy_end_eq]
      simp
    · intro i hi
      rw [fm (G+i) (Or.inr (Or.inl (by omega))) (Or.inr (by omega))]
      exact up.records_eq i hi
    · intro i
      rw [fm (D+i.val) (Or.inr (Or.inl (by omega))) (Or.inr (by omega))]
      exact up.outputs_eq i
    · intro i hi hmeta hd ht ho hnt hnu ha hg
      rw [fm i (by omega) hmeta,up.memory_eq i hi hd ht ho hnt hnu ha hg]
      exact tm i (by omega) (by omega)
  · have hW := wordLength_pos cap
    have h0 := wordLength_mono (show E ≤ cap by omega)
    have h43 := wordLength_mono (show E+43 ≤ cap by omega)
    have hc := wordLength_mono hcountC
    have htestCost : neuronTermsTestCost s ≤ 123*wordLength cap := by
      rw [neuronTermsTestCost,hE,hcount]; omega
    have hscale := Nat.le_mul_of_pos_left (wordLength cap) (show 0<B+1 by omega)
    dsimp only [tested,neuronTermsTestResult] at ucost
    change result.elapsed ≤ _ at fcost
    nlinarith only [ucost,fcost,htestCost,hscale]

end Autoformalization.ReLUQuadrature
