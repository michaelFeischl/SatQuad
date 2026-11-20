module

public import Autoformalization.ReLUQuadrature.MachineSumWordsMemory

/-! One actual whole-word addition, source-record append and accumulator-table swap. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure SumWordsIterationPost (before after : MachineState) (B L R O G N : ℕ)
    (left right : Fin B → ℕ) : Prop where
  pc_eq : after.pc=29
  halted_eq : after.halted=false
  count_eq : after.memory 13=before.memory 13-1
  input_pointer_eq : after.memory 15=L
  wire_eq : after.memory 8=N+1+16*B
  gate_pointer_eq : after.memory 12=G+3+48*B
  current_eq : after.memory 23=O
  spare_eq : after.memory 31=R
  records_eq : ∀ i (hi : i<([0,0,0]++rippleWordRecords B (N+1) left right N).length),
    after.memory (G+i)=([0,0,0]++rippleWordRecords B (N+1) left right N)[i]
  outputs_eq : ∀ i : Fin B, after.memory (O+i.val)=N+1+16*(B-1-i.val)+13
  metadata_eq : ∀ i∈[18,19,20,30], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉sumWordsScratch → (i<G ∨ G+3+48*B ≤ i) →
    (i<O ∨ O+B ≤ i) → after.memory i=before.memory i

theorem sumWordsPrepareResult_memory (s : MachineState) (i : ℕ) (hi : i∉sumWordsScratch) :
    (sumWordsPrepareResult s).memory i=s.memory i := by
  have h4 : i≠4 := by intro h; subst i; exact hi (by decide)
  have h5 : i≠5 := by intro h; subst i; exact hi (by decide)
  have h6 : i≠6 := by intro h; subst i; exact hi (by decide)
  have h7 : i≠7 := by intro h; subst i; exact hi (by decide)
  simp [sumWordsPrepareResult,MachineState.write,h4,h5,h6,h7]

theorem sumWordsFooterResult_memory (s : MachineState) (i : ℕ) (hi : i∉sumWordsScratch) :
    (sumWordsFooterResult s).memory i=s.memory i := by
  have h13 : i≠13 := by intro h; subst i; exact hi (by decide)
  have h15 : i≠15 := by intro h; subst i; exact hi (by decide)
  have h16 : i≠16 := by intro h; subst i; exact hi (by decide)
  have h22 : i≠22 := by intro h; subst i; exact hi (by decide)
  have h23 : i≠23 := by intro h; subst i; exact hi (by decide)
  have h31 : i≠31 := by intro h; subst i; exact hi (by decide)
  simp [sumWordsFooterResult,MachineState.write,h13,h15,h16,h22,h23,h31]

/-- The original head word is added to the actual tail accumulator; every gate and store is executed. -/
theorem machineSteps_sumWords_iteration (tail : Program) (o : Oracle) (s : MachineState)
    (B L R O G N cap : ℕ) (left right : Fin B → ℕ)
    (hp : s.pc=29) (hh : s.halted=false) (hc : s.memory 13≠0) (hcC : s.memory 13 ≤ cap)
    (hptr : s.memory 15=L+B) (hB : s.memory 20=B) (hR : s.memory 23=R) (hO : s.memory 31=O)
    (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hL : 32 ≤ L) (hRbase : 32 ≤ R) (hObase : 32 ≤ O)
    (hLG : L+B ≤ G) (hRG : R+B ≤ G) (hOG : O+B ≤ G)
    (hOL : O+B ≤ L ∨ L+B ≤ O) (hOR : O+B ≤ R ∨ R+B ≤ O)
    (hGC : G+3+48*B ≤ cap) (hNC : N+1+16*B ≤ cap)
    (hleft : ∀ i : Fin B, s.memory (L+i.val)=left i)
    (hright : ∀ i : Fin B, s.memory (R+i.val)=right i)
    (hleftC : ∀ i, left i ≤ cap) (hrightC : ∀ i, right i ≤ cap) :
    ∃ result, machineSteps (sumWordsMachinePrefix++tail) o (194*B+26) s=some result ∧
      SumWordsIterationPost s result B L R O G N left right ∧
      result.elapsed ≤ s.elapsed+40000*(B+1)*wordLength cap := by
  let pre0 := sumWordsHeaderInstructions++relocateProgram 9 sumWordsZeroPrefix
  have hpre0 : pre0.length=29 := by simp [pre0,sumWordsHeaderInstructions,sumWordsZeroPrefix_length]
  let prepared := sumWordsPrepareResult s
  have hpRun : machineSteps (sumWordsMachinePrefix++tail) o 5 s=some prepared := by
    simpa only [pre0,sumWordsMachinePrefix,List.append_assoc] using machineSteps_sumWords_prepare pre0
      (relocateProgram 34 addWordsMachinePrefix++sumWordsFooterInstructions++sumWordsEmptyInstructions++tail)
      hpre0 o s hp hh hc
  let localFrame := {prepared with pc:=0,elapsed:=0}
  have lm (i : ℕ) (hi : i∉sumWordsScratch) : localFrame.memory i=s.memory i :=
    sumWordsPrepareResult_memory s i hi
  obtain ⟨r,hr,post,rcost⟩ := machineSteps_addWords [] o B L R O G N cap left right localFrame rfl hh
    (by simp [localFrame,prepared,sumWordsPrepareResult,MachineState.write,hptr])
    (by simp [localFrame,prepared,sumWordsPrepareResult,MachineState.write,hR,hB])
    (by simp [localFrame,prepared,sumWordsPrepareResult,MachineState.write,hO,hB])
    (by simp [localFrame,prepared,sumWordsPrepareResult,MachineState.write,hB])
    (by simpa [localFrame,prepared,sumWordsPrepareResult,MachineState.write] using hN)
    (by simpa [localFrame,prepared,sumWordsPrepareResult,MachineState.write] using hG)
    hL hRbase hObase (by omega) hLG hRG hOG hOL hOR hGC hNC
    (fun i => (lm _ (not_mem_sumWordsScratch _ (by omega))).trans (hleft i))
    (fun i => (lm _ (not_mem_sumWordsScratch _ (by omega))).trans (hright i)) hleftC hrightC
  simp only [List.append_nil] at hr
  let pre := pre0++sumWordsPrepareInstructions
  have hpre : pre.length=34 := by simp [pre,hpre0,sumWordsPrepareInstructions]
  obtain ⟨atime,haGlobal,haReloc⟩ := machineSteps_relocate pre addWordsMachinePrefix
    (sumWordsFooterInstructions++sumWordsEmptyInstructions++tail) 34 hpre o (194*B+14)
    localFrame r hr prepared.elapsed
  have hentry : localFrame.relocate 34 prepared.elapsed=prepared := rfl
  rw [hentry] at haGlobal
  let actual := r.relocate 34 atime
  have haRun : machineSteps (sumWordsMachinePrefix++tail) o (194*B+14) prepared=some actual := by
    simpa only [pre,pre0,sumWordsMachinePrefix,List.append_assoc] using haGlobal
  have am (i : ℕ) (hi : i∉sumWordsScratch) (hrec : i<G ∨ G+3+48*B ≤ i)
      (hout : i<O ∨ O+B ≤ i) : actual.memory i=s.memory i := by
    change r.memory i=s.memory i
    have hri : i∉rippleLoopScratch := by
      simp only [sumWordsScratch,List.mem_cons,not_or] at hi
      exact hi.2.2.2.2.2
    rw [post.memory_eq i hri hrec hout]
    exact lm i hi
  have ameta (i : ℕ) (hi : i∈[13,15,18,19,20,23,30,31]) : actual.memory i=s.memory i := by
    have hlo : i<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have hri : i∉rippleLoopScratch := by
      simp only [rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    change r.memory i=s.memory i
    rw [post.memory_eq i hri (Or.inl (by omega)) (Or.inl (by omega))]
    have h4 : i≠4 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have h5 : i≠5 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have h6 : i≠6 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have h7 : i≠7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    simp [localFrame,prepared,sumWordsPrepareResult,MachineState.write,h4,h5,h6,h7]
  have apc : actual.pc=241 := by change 34+r.pc=241; rw [post.pc_eq]
  let result := sumWordsFooterResult actual
  have hfRun : machineSteps (sumWordsMachinePrefix++tail) o 7 actual=some result := by
    have hlen : (pre++relocateProgram 34 addWordsMachinePrefix).length=241 := by
      simp [hpre,addWordsMachinePrefix_length]
    simpa only [pre,pre0,sumWordsMachinePrefix,List.append_assoc] using
      machineSteps_sumWords_footer (pre++relocateProgram 34 addWordsMachinePrefix)
        (sumWordsEmptyInstructions++tail) hlen o actual apc post.halted_eq
  have fm (i : ℕ) (hi : i∉sumWordsScratch) (hrec : i<G ∨ G+3+48*B ≤ i)
      (hout : i<O ∨ O+B ≤ i) : result.memory i=s.memory i := by
    rw [sumWordsFooterResult_memory actual i hi]
    exact am i hi hrec hout
  refine ⟨result,?_,?_,?_⟩
  · rw [show 194*B+26=5+((194*B+14)+7) by omega,machineSteps_add,hpRun,Option.bind_some,
      machineSteps_add,haRun,Option.bind_some]
    exact hfRun
  · refine ⟨rfl,post.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      post.input_eq,post.answer_eq,post.output_eq,post.query_eq,post.history_eq,fm⟩
    · simp [result,sumWordsFooterResult,MachineState.write,ameta]
    · simp [result,sumWordsFooterResult,MachineState.write,ameta,hptr,hB]
    · simpa [result,sumWordsFooterResult,MachineState.write,actual,MachineState.relocate] using post.wire_eq
    · simpa [result,sumWordsFooterResult,MachineState.write,actual,MachineState.relocate] using post.pointer_eq
    · simp [result,sumWordsFooterResult,MachineState.write,ameta,hO]
    · simp [result,sumWordsFooterResult,MachineState.write,ameta,hR]
    · intro i hi
      rw [sumWordsFooterResult_memory actual _ (not_mem_sumWordsScratch _ (by omega))]
      exact post.records_eq i hi
    · intro i
      rw [sumWordsFooterResult_memory actual _ (not_mem_sumWordsScratch _ (by omega))]
      exact post.sums_eq i
    · intro i hi
      have hlo : i<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
      apply fm i _ (Or.inl (by omega)) (Or.inl (by omega))
      simp only [sumWordsScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
  · have hK := wordLength_pos cap
    have hBW := Nat.le_mul_of_pos_right B hK
    have hcW := wordLength_mono hcC
    have hptrW := wordLength_mono (show L+B ≤ cap by omega)
    have hBW' := wordLength_mono (show B ≤ cap by omega)
    have hRW := wordLength_mono (show R ≤ cap by omega)
    have hOW := wordLength_mono (show O ≤ cap by omega)
    have hpCost : sumWordsPrepareCost s ≤ 125*wordLength cap := by
      simp only [sumWordsPrepareCost,hptr,hB,hR,hO]
      omega
    have hfCost : sumWordsFooterCost actual ≤ 200*wordLength cap := by
      simp only [sumWordsFooterCost,ameta 15 (by simp),ameta 20 (by simp),ameta 13 (by simp),
        ameta 23 (by simp),ameta 31 (by simp),hptr,hB,hR,hO]
      omega
    change r.elapsed ≤ 0+23000*(B+1)*wordLength cap at rcost
    change atime+0 ≤ s.elapsed+sumWordsPrepareCost s+r.elapsed+(194*B+14)*(3*wordLength 34) at haReloc
    rw [show wordLength 34=6 from rfl] at haReloc
    change atime+sumWordsFooterCost actual ≤ _
    nlinarith only [rcost,haReloc,hpCost,hfCost,hK,hBW]

end Autoformalization.ReLUQuadrature
