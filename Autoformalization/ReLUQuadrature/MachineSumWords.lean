module

public import Autoformalization.ReLUQuadrature.MachineSumWordsLoop

/-! Actual closed 250-instruction compiler for the existing finite-word sum circuit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def sumWordsMachineFuel (n B : ℕ) : ℕ := if B=0 then 3 else 194*n*B+30*n+5*B+23

def sumWordsFinalTables (n B T O : ℕ) : ℕ × ℕ := if B=0 then (T,O) else sumWordsTables n T O

structure SumWordsMachinePost {m N n B : ℕ} (before after : MachineState)
    (base : GateChain m N) (wiring : Fin (n*B) → Fin N) (L T O G : ℕ) : Prop where
  pc_eq : after.pc=250
  halted_eq : after.halted=false
  count_eq : after.memory 13=0
  input_pointer_eq : after.memory 15=L
  wire_eq : after.memory 8=N+(BooleanCircuit.sumWords n B).gateCount
  gate_pointer_eq : after.memory 12=G+3*(BooleanCircuit.sumWords n B).gateCount
  current_eq : after.memory 23=(sumWordsFinalTables n B T O).1
  spare_eq : after.memory 31=(sumWordsFinalTables n B T O).2
  records_eq : ∀ i, i<3*(BooleanCircuit.sumWords n B).gateCount →
    (base.splice (BooleanCircuit.sumWords n B).chain wiring).1.ramWords[base.ramWords.length+i]? =
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory (after.memory 23+i.val)=
    ((base.splice (BooleanCircuit.sumWords n B).chain wiring).2 ((BooleanCircuit.sumWords n B).outputs i)).val
  input_table_eq : ∀ i : Fin (n*B), after.memory (L+i.val)=(wiring i).val
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  metadata_eq : ∀ i∈[18,19,20,30], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉sumWordsScratch →
    (i<G ∨ G+3*(BooleanCircuit.sumWords n B).gateCount ≤ i) →
    (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) → after.memory i=before.memory i

/-- Positive-width execution: derive the pointer, emit the base false gate, then run every real adder. -/
theorem machineSteps_sumWords_positive (tail : Program) (o : Oracle) {m N : ℕ} (base : GateChain m N)
    (n B : ℕ) (wiring : Fin (n*(B+1)) → Fin N) (s : MachineState) (L T O G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hn : s.memory 18=n) (hL : s.memory 19=L)
    (hB : s.memory 20=B+1) (hT : s.memory 23=T) (hO : s.memory 31=O)
    (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hLbase : 32 ≤ L) (hTbase : 32 ≤ T) (hObase : 32 ≤ O)
    (hLG : L+n*(B+1) ≤ G) (hTG : T+(B+1) ≤ G) (hOG : O+(B+1) ≤ G)
    (hTL : T+(B+1) ≤ L ∨ L+n*(B+1) ≤ T)
    (hOL : O+(B+1) ≤ L ∨ L+n*(B+1) ≤ O) (hOT : O+(B+1) ≤ T ∨ T+(B+1) ≤ O)
    (hGC : G+3*(BooleanCircuit.sumWords n (B+1)).gateCount ≤ cap)
    (hNC : N+(BooleanCircuit.sumWords n (B+1)).gateCount ≤ cap)
    (hinputs : ∀ i : Fin (n*(B+1)), s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (sumWordsMachinePrefix++tail) o (sumWordsMachineFuel n (B+1)) s=some result ∧
      SumWordsMachinePost s result base wiring L T O G ∧
      result.elapsed ≤ s.elapsed+100000*(n+1)*(B+2)*wordLength cap := by
  have hgatepos : 1 ≤ (BooleanCircuit.sumWords n (B+1)).gateCount := by rw [BooleanCircuit.sumWords_gateCount]; omega
  obtain ⟨head,hhead,hpc,hhhead,h13,h15,hmem,hi,ha,ho,hq,hhist,hcost⟩ :=
    machineSteps_sumWords_header tail o s n L (B+1) cap hp hh hn hL hB (by omega) (by omega) (by omega)
  let localFrame := {head with pc:=0,elapsed:=0}
  obtain ⟨z,hz,zpc,zh,z8,z12,ztable,zrecords,zi,za,zo,zq,zhist,zmem,zcost⟩ :=
    machineSteps_sumWords_zeroWord [] o localFrame (B+1) T G N cap rfl hhhead
      ((hmem 20 (by decide) (by decide) (by decide)).trans hB)
      ((hmem 23 (by decide) (by decide) (by decide)).trans hT)
      ((hmem 8 (by decide) (by decide) (by decide)).trans hN)
      ((hmem 12 (by decide) (by decide) (by decide)).trans hG)
      hTbase hTG (by omega) (by omega)
  simp only [List.append_nil] at hz
  let afterInit := sumWordsPrepareInstructions++relocateProgram 34 addWordsMachinePrefix++
    sumWordsFooterInstructions++sumWordsEmptyInstructions++tail
  obtain ⟨ztime,hzGlobal,hzReloc⟩ := machineSteps_relocate sumWordsHeaderInstructions sumWordsZeroPrefix
    afterInit 9 rfl o (5*(B+1)+16) localFrame z hz head.elapsed
  have hentry : localFrame.relocate 9 head.elapsed=head := by
    change {head with pc:=9}=head
    rw [← hpc]
  rw [hentry] at hzGlobal
  let initialized := z.relocate 9 ztime
  have hzRun : machineSteps (sumWordsMachinePrefix++tail) o (5*(B+1)+16) head=some initialized := by
    simpa only [afterInit,sumWordsMachinePrefix,List.append_assoc] using hzGlobal
  have zm (i : ℕ) (his : i∉sumWordsScratch) (htab : i<T ∨ T+(B+1) ≤ i)
      (hrec : i<G ∨ G+3 ≤ i) : initialized.memory i=s.memory i := by
    have hii : i∉sumWordsInitScratch := by
      simp only [sumWordsInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp only [sumWordsScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at his
      omega
    have h13i : i≠13 := by intro h; subst i; exact his (by decide)
    have h15i : i≠15 := by intro h; subst i; exact his (by decide)
    have h22i : i≠22 := by intro h; subst i; exact his (by decide)
    change z.memory i=s.memory i
    rw [zmem i hii htab hrec]
    exact hmem i h13i h15i h22i
  have zl (i : ℕ) (hi32 : i<32) (his : i∉sumWordsInitScratch) : initialized.memory i=head.memory i :=
    zmem i his (Or.inl (by omega)) (Or.inl (by omega))
  have zpcGlobal : initialized.pc=29 := by change 9+z.pc=29; rw [zpc]
  have zcount : initialized.memory 13=n+0 := by rw [zl 13 (by decide) (by decide),h13,Nat.add_zero]
  have zptr : initialized.memory 15=L+n*(B+1) := (zl 15 (by decide) (by decide)).trans h15
  obtain ⟨r,hr,post,rcost⟩ := machineSteps_sumWords_loop tail o base n B wiring initialized 0 L T O G cap
    zpcGlobal zh zcount zptr
    ((zm 20 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans hB)
    ((zl 23 (by decide) (by decide)).trans ((hmem 23 (by decide) (by decide) (by decide)).trans hT))
    ((zl 31 (by decide) (by decide)).trans ((hmem 31 (by decide) (by decide) (by decide)).trans hO))
    z8 z12 hLbase hTbase hObase hLG hTG hOG hTL hOL hOT
    (by have hle := Nat.le_mul_of_pos_right n (show 0<B+1 by omega); omega)
    hGC hNC
    (fun i => (zm _ (not_mem_sumWordsScratch _ (by omega)) (by omega) (Or.inl (by omega))).trans (hinputs i))
    ztable zrecords
  let result := {r with pc:=250,elapsed:=r.elapsed+25}
  let pre := sumWordsHeaderInstructions++relocateProgram 9 sumWordsZeroPrefix
  have hpre : pre.length=29 := by simp [pre,sumWordsHeaderInstructions,sumWordsZeroPrefix_length]
  have hexit : machineSteps (sumWordsMachinePrefix++tail) o 1 r=some result := by
    simpa only [pre,sumWordsMachinePrefix,List.append_assoc] using machineSteps_sumWords_exit pre
      (relocateProgram 34 addWordsMachinePrefix++
        sumWordsFooterInstructions++sumWordsEmptyInstructions++tail) hpre o r post.pc_eq post.halted_eq post.count_eq
  have fm (i : ℕ) (his : i∉sumWordsScratch)
      (hrec : i<G ∨ G+3*(BooleanCircuit.sumWords n (B+1)).gateCount ≤ i)
      (htab : i<T ∨ T+(B+1) ≤ i) (hout : i<O ∨ O+(B+1) ≤ i) : result.memory i=s.memory i := by
    change r.memory i=s.memory i
    rw [post.memory_eq i his hrec htab hout]
    exact zm i his htab (by omega)
  refine ⟨result,?_,?_,?_⟩
  · have hfuel : sumWordsMachineFuel n (B+1)=(4*n+6)+((5*(B+1)+16)+(n*(194*(B+1)+26)+1)) := by
      simp only [sumWordsMachineFuel,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte]
      ring
    rw [hfuel,machineSteps_add,hhead,Option.bind_some,machineSteps_add,hzRun,Option.bind_some,
      machineSteps_add,hr,Option.bind_some]
    exact hexit
  · refine ⟨rfl,post.halted_eq,post.count_eq,post.input_pointer_eq,post.wire_eq,post.gate_pointer_eq,
      post.current_eq,post.spare_eq,post.records_eq,?_,?_,?_,?_,
      post.input_eq.trans zi |>.trans hi,post.answer_eq.trans za |>.trans ha,
      post.output_eq.trans zo |>.trans ho,post.query_eq.trans zq |>.trans hq,
      post.history_eq.trans zhist |>.trans hhist,fm⟩
    · intro i
      change r.memory (r.memory 23+i.val)=_
      rw [post.current_eq]
      exact post.outputs_eq i
    · intro i
      rw [fm _ (not_mem_sumWordsScratch _ (by omega)) (Or.inl (by omega)) (by omega) (by omega)]
      exact hinputs i
    · intro i
      apply fm _ _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      simp only [sumWordsScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    · intro i his
      have hlo : i<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at his; omega
      apply fm i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      simp only [sumWordsScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at his
      omega
  · have hK := wordLength_pos cap
    have hBW := Nat.le_mul_of_pos_right (B+1) hK
    change z.elapsed ≤ 0+2000*((B+1)+1)*wordLength cap at zcost
    change ztime+0 ≤ head.elapsed+z.elapsed+(5*(B+1)+16)*(3*wordLength 9) at hzReloc
    rw [show wordLength 9=4 from rfl] at hzReloc
    change r.elapsed ≤ ztime+40000*n*(B+2)*wordLength cap at rcost
    change r.elapsed+25 ≤ _
    nlinarith only [hcost,zcost,hzReloc,rcost,hK,hBW,Nat.zero_le (n*wordLength cap),Nat.zero_le (n*B*wordLength cap)]

/-- All widths, including literal width-zero projection with no emitted gate. -/
theorem machineSteps_sumWords (tail : Program) (o : Oracle) {m N : ℕ} (base : GateChain m N)
    (n B : ℕ) (wiring : Fin (n*B) → Fin N) (s : MachineState) (L T O G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hn : s.memory 18=n) (hL : s.memory 19=L)
    (hB : s.memory 20=B) (hT : s.memory 23=T) (hO : s.memory 31=O)
    (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hLbase : 32 ≤ L) (hTbase : 32 ≤ T) (hObase : 32 ≤ O)
    (hLG : L+n*B ≤ G) (hTG : T+B ≤ G) (hOG : O+B ≤ G)
    (hTL : T+B ≤ L ∨ L+n*B ≤ T)
    (hOL : O+B ≤ L ∨ L+n*B ≤ O) (hOT : O+B ≤ T ∨ T+B ≤ O)
    (hGC : G+3*(BooleanCircuit.sumWords n B).gateCount ≤ cap)
    (hNC : N+(BooleanCircuit.sumWords n B).gateCount ≤ cap)
    (hinputs : ∀ i : Fin (n*B), s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (sumWordsMachinePrefix++tail) o (sumWordsMachineFuel n B) s=some result ∧
      SumWordsMachinePost s result base wiring L T O G ∧
      result.elapsed ≤ s.elapsed+100000*(n+1)*(B+1)*wordLength cap := by
  cases B with
  | succ B =>
    exact machineSteps_sumWords_positive tail o base n B wiring s L T O G cap hp hh hn hL
      hB hT hO hN hG hLbase hTbase hObase hLG hTG hOG hTL hOL hOT hGC hNC hinputs
  | zero =>
    let result := sumWordsEmptyResult s
    have fm (i : ℕ) (his : i∉sumWordsScratch) : result.memory i=s.memory i := by
      have h13i : i≠13 := by intro h; subst i; exact his (by decide)
      have h15i : i≠15 := by intro h; subst i; exact his (by decide)
      simp [result,sumWordsEmptyResult,MachineState.write,h13i,h15i]
    refine ⟨result,machineSteps_sumWords_empty tail o s hp hh hB,?_,?_⟩
    · refine ⟨rfl,hh,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,fun i hi _ _ _ => fm i hi⟩
      · simp [result,sumWordsEmptyResult,MachineState.write]
      · simpa [result,sumWordsEmptyResult,MachineState.write] using hL
      · simpa [result,sumWordsEmptyResult,MachineState.write,BooleanCircuit.sumWords_zero_width_gateCount] using hN
      · simpa [result,sumWordsEmptyResult,MachineState.write,BooleanCircuit.sumWords_zero_width_gateCount] using hG
      · simpa [result,sumWordsEmptyResult,MachineState.write,sumWordsFinalTables] using hT
      · simpa [result,sumWordsEmptyResult,MachineState.write,sumWordsFinalTables] using hO
      · intro i hi
        simp only [BooleanCircuit.sumWords_zero_width_gateCount,Nat.mul_zero,not_lt_zero] at hi
      · exact fun i => Fin.elim0 i
      · intro i
        have hi := i.isLt
        simp only [Nat.mul_zero,not_lt_zero] at hi
      · intro i
        apply fm
        simp only [sumWordsScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        omega
      · intro i hi
        apply fm
        simp only [sumWordsScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        omega
    · have hK := wordLength_pos cap
      have hLW := wordLength_mono (show L ≤ cap by omega)
      change s.elapsed+68+wordLength (s.memory 19) ≤ _
      rw [hL]
      nlinarith only [hK,hLW,Nat.zero_le (n*wordLength cap)]

end Autoformalization.ReLUQuadrature
