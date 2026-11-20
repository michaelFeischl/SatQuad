module

public import Autoformalization.ReLUQuadrature.MachineConstantMultiplierSteps

/-! Actual zero-word RAM initialization and frames for the unsigned multiplier loop. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def constantMultiplierInitScratch : List ℕ := [4,5,6,7,8,9,10,11,12,14]
def constantMultiplierScratch : List ℕ := 13::15::multiplierScratch

theorem not_mem_constantMultiplierInitScratch (i : ℕ) (hi : 32 ≤ i) : i∉constantMultiplierInitScratch := by
  simp only [constantMultiplierInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem not_mem_constantMultiplierScratch (i : ℕ) (hi : 32 ≤ i) : i∉constantMultiplierScratch := by
  simp only [constantMultiplierScratch,List.mem_cons,not_or]
  exact ⟨by omega,by omega,not_mem_multiplierScratch i hi⟩

/-- Literal source zeroWord: one real false gate followed by B actual RAM stores. -/
theorem machineSteps_constantMultiplier_zeroWord (tail : Program) (o : Oracle) (s : MachineState)
    (B T G n cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (hB : s.memory 20=B) (hT : s.memory 23=T) (hn : s.memory 8=n) (hG : s.memory 12=G)
    (hbase : 32 ≤ T) (hTG : T+B ≤ G) (hGC : G+3 ≤ cap) (hnC : n+1 ≤ cap) :
    ∃ result, machineSteps (constantMultiplierMachinePrefix++tail) o (5*B+16) s=some result ∧
      result.pc=20 ∧ result.halted=false ∧ result.memory 8=n+1 ∧ result.memory 12=G+3 ∧
      (∀ i : Fin B, result.memory (T+i.val)=n) ∧
      (∀ i : Fin 3, result.memory (G+i.val)=0) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      (∀ i, i∉constantMultiplierInitScratch → (i<T ∨ T+B ≤ i) → (i<G ∨ G+3 ≤ i) → result.memory i=s.memory i) ∧
      result.elapsed ≤ s.elapsed+2000*(B+1)*wordLength cap := by
  let init := constantMultiplierInitResult s
  let af := {init with pc:=0,elapsed:=0}
  let ar := appendGateResult af n G ⟨0,0,0⟩
  have hinit := machineSteps_constantMultiplier_init tail o s hp hh
  have harun := machineSteps_appendGate_from_state [] o af rfl hh rfl
    (show 32 ≤ af.memory 12 from by change 32 ≤ s.memory 12; omega)
  change machineSteps appendGatePrefix o 7 af=some (appendGateResult af (s.memory 8) (s.memory 12) ⟨0,0,0⟩) at harun
  rw [hn,hG] at harun
  let afterFill := constantMultiplierLoadInstructions++relocateProgram 22 multiplierMachinePrefix++
    constantMultiplierFooterInstructions++tail
  obtain ⟨atime,haGlobal,haReloc⟩ := machineSteps_relocate constantMultiplierInitInstructions appendGatePrefix
    (relocateProgram 14 fillPrefix++afterFill) 7 rfl o 7 af ar harun init.elapsed
  have haentry : af.relocate 7 init.elapsed=init := rfl
  rw [haentry] at haGlobal
  let actualGate := ar.relocate 7 atime
  have haRun : machineSteps (constantMultiplierMachinePrefix++tail) o 7 init=some actualGate := by
    simpa only [afterFill,constantMultiplierMachinePrefix,List.append_assoc] using haGlobal
  obtain ⟨apc,ah,a8,a12,_,ai,aa,ao,aq,ahist,acost⟩ := appendGateResult_frame af n G (by omega) ⟨0,0,0⟩
  have alow (i : ℕ) (hi : i<32) (h8 : i≠8) (h9 : i≠9) (h10 : i≠10)
      (h11 : i≠11) (h12 : i≠12) (h14 : i≠14) : actualGate.memory i=af.memory i := by
    change ar.memory i=af.memory i
    rw [appendGateResult_memory af n G ⟨0,0,0⟩ i h8 h9 h10 h11 h12 h14,
      storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  have am (i : ℕ) (hi : i∉constantMultiplierInitScratch) :
      actualGate.memory i=storeWordsMemory s.memory G [0,0,0] i := by
    simp only [constantMultiplierInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    obtain ⟨h4,h5,h6,h7,h8,h9,h10,h11,h12,h14⟩ := hi
    change ar.memory i=_
    rw [appendGateResult_memory af n G ⟨0,0,0⟩ i h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [af,init,constantMultiplierInitResult,MachineState.write,h4,h5,h6,h9,h10,h11,h14]
  have a4 : actualGate.memory 4=B := by
    rw [alow 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hB
  have a5 : actualGate.memory 5=T := by
    rw [alow 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hT
  have a6 : actualGate.memory 6=n := by
    rw [alow 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hn
  let ff := {actualGate with pc:=0,elapsed:=0}
  have hfillEntry : fillEntry ff B T n=ff := by
    rw [← a4,← a5,← a6]
    exact fillEntry_eq_self ff rfl ah
  obtain ⟨fr,hfrun,fpc,fh,_,_,_,_,fi,fa,fo,fq,fhist,ftable,fmem,foutside,fcost⟩ :=
    machineSteps_fill_spec [] o ff B T n cap hbase (by omega) (by omega)
  rw [hfillEntry] at hfrun
  simp only [List.append_nil] at hfrun
  let pre := constantMultiplierInitInstructions++relocateProgram 7 appendGatePrefix
  have hpre : pre.length=14 := by decide
  obtain ⟨ftime,hfGlobal,hfReloc⟩ := machineSteps_relocate pre fillPrefix afterFill 14 hpre o
    (5*B+2) ff fr hfrun actualGate.elapsed
  have hfentry : ff.relocate 14 actualGate.elapsed=actualGate := by
    have hpc : actualGate.pc=14 := by change 7+ar.pc=14; change ar.pc=7 at apc; omega
    change {actualGate with pc:=14}=actualGate
    rw [← hpc]
  rw [hfentry] at hfGlobal
  let result := fr.relocate 14 ftime
  have hfRun : machineSteps (constantMultiplierMachinePrefix++tail) o (5*B+2) actualGate=some result := by
    simpa only [pre,afterFill,constantMultiplierMachinePrefix,List.append_assoc] using hfGlobal
  have fm (i : ℕ) (hi : i∉constantMultiplierInitScratch) (hout : i<T ∨ T+B ≤ i)
      (hrec : i<G ∨ G+3 ≤ i) : result.memory i=s.memory i := by
    have hr : i < 4 ∨ 7 < i := by
      simp only [constantMultiplierInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
      omega
    change fr.memory i=s.memory i
    rw [foutside i hr hout]
    change actualGate.memory i=s.memory i
    rw [am i hi,storeWordsMemory_outside _ _ _ _ (by simpa using hrec)]
  refine ⟨result,?_,?_,fh,?_,?_,ftable,?_,fi.trans ai,fa.trans aa,fo.trans ao,fq.trans aq,
    fhist.trans ahist,fm,?_⟩
  · rw [show 5*B+16=7+(7+(5*B+2)) by omega,machineSteps_add,hinit,Option.bind_some,
      machineSteps_add,haRun,Option.bind_some]
    exact hfRun
  · change 14+fr.pc=20
    rw [fpc]
  · change fr.memory 8=n+1
    rw [foutside 8 (Or.inr (by decide)) (Or.inl (by omega))]
    exact a8
  · change fr.memory 12=G+3
    rw [foutside 12 (Or.inr (by decide)) (Or.inl (by omega))]
    exact a12
  · intro i
    change fr.memory (G+i.val)=0
    rw [foutside _ (Or.inr (by omega)) (Or.inr (by omega))]
    change actualGate.memory (G+i.val)=0
    rw [am _ (not_mem_constantMultiplierInitScratch _ (by omega))]
    have hg := storeWordsMemory_get s.memory G [0,0,0] i
    fin_cases i <;> exact hg
  · have hK := wordLength_pos cap
    have hBC := wordLength_mono (show B ≤ cap by omega)
    have hTC := wordLength_mono (show T ≤ cap by omega)
    have hnW := wordLength_mono (show n ≤ cap by omega)
    have hc := appendGateCost_le n G ⟨0,0,0⟩ cap (by omega) (by omega) (by simp) (by simp) (by simp)
    have hinitCost : constantMultiplierInitCost s ≤ 92*wordLength cap := by
      simp only [constantMultiplierInitCost,hn,hB,hT]
      omega
    change ar.elapsed=0+appendGateCost n G ⟨0,0,0⟩ at acost
    change atime+0 ≤ s.elapsed+constantMultiplierInitCost s+ar.elapsed+7*(3*wordLength 7) at haReloc
    change fr.elapsed ≤ 0+100*(B+1)*wordLength cap at fcost
    change ftime+0 ≤ atime+fr.elapsed+(5*B+2)*(3*wordLength 14) at hfReloc
    rw [show wordLength 7=3 from rfl] at haReloc
    rw [show wordLength 14=4 from rfl] at hfReloc
    have hBW := Nat.le_mul_of_pos_right B hK
    change ftime ≤ _
    nlinarith only [hK,hBW,hinitCost,hc,acost,haReloc,fcost,hfReloc]

structure ConstantMultiplierIterationPost (before after : MachineState) (bit : Bool) (B L T O G v : ℕ)
    (inputs previous : Fin B → ℕ) : Prop where
  pc_eq : after.pc=20
  remaining_eq : after.memory 13=before.memory 13-1
  bits_pointer_eq : after.memory 15=before.memory 15+1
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
  metadata_eq : ∀ i∈[18,19,20,30], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉constantMultiplierScratch → (i<G ∨ G+3+(if bit then 48*B else 0) ≤ i) →
    (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) → after.memory i=before.memory i


theorem constantMultiplierScratch_not_mem_step (i : ℕ) (hi : i∉constantMultiplierScratch) : i∉multiplierScratch := by
  simp only [constantMultiplierScratch,List.mem_cons,not_or] at hi
  exact hi.2.2

theorem constantMultiplierFooterResult_memory (s : MachineState) (i : ℕ)
    (hi : i∉constantMultiplierScratch) : (constantMultiplierFooterResult s).memory i=s.memory i := by
  have h13 : i≠13 := by intro h; subst i; exact hi (by decide)
  have h15 : i≠15 := by intro h; subst i; exact hi (by decide)
  have h22 : i≠22 := by intro h; subst i; exact hi (by decide)
  simp [constantMultiplierFooterResult,MachineState.write,h13,h15,h22]

/-- Whole-loop state, with records and outputs of the original source circuit fold. -/
structure ConstantMultiplierLoopPost {m n B : ℕ} (before after : MachineState)
    (base : GateChain m n) (c : BooleanCircuit B B) (wiring : Fin B → Fin n)
    (bits : List Bool) (L T O A G : ℕ) : Prop where
  pc_eq : after.pc=253
  halted_eq : after.halted=false
  remaining_eq : after.memory 13=0
  bits_pointer_eq : after.memory 15=A+bits.length
  wire_eq : after.memory 8=n+c.gateCount+multiplierRemainingGates B bits
  pointer_eq : after.memory 12=G+3*multiplierRemainingGates B bits
  current_pointer_eq : after.memory 23=(multiplierTables bits T O).1
  spare_pointer_eq : after.memory 31=(multiplierTables bits T O).2
  records_eq : ∀ i, i<3*multiplierRemainingGates B bits →
    (base.splice (bits.foldl (fun d bit => BooleanCircuit.multiplierStep bit d) c).chain wiring).1.ramWords[
      (base.splice c.chain wiring).1.ramWords.length+i]? = some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory ((multiplierTables bits T O).1+i.val)=
    ((base.splice (bits.foldl (fun d bit => BooleanCircuit.multiplierStep bit d) c).chain wiring).2
      ((bits.foldl (fun d bit => BooleanCircuit.multiplierStep bit d) c).outputs i)).val
  input_table_eq : ∀ i : Fin B, after.memory (L+i.val)=(wiring i).val
  bits_table_eq : ∀ i : Fin bits.length, after.memory (A+i.val)=bits[i.val].toNat
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  metadata_eq : ∀ i∈[18,19,20,30], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉constantMultiplierScratch → (i<G ∨ G+3*multiplierRemainingGates B bits ≤ i) →
    (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) → after.memory i=before.memory i

/-- Whole core result includes its actual initial false gate in the frame and source suffix. -/
structure ConstantMultiplierCorePost {m n B : ℕ} (before after : MachineState)
    (base : GateChain m n) (wiring : Fin B → Fin n)
    (bits : List Bool) (L T O A G : ℕ) : Prop where
  pc_eq : after.pc=253
  halted_eq : after.halted=false
  remaining_eq : after.memory 13=0
  bits_pointer_eq : after.memory 15=A+bits.length
  wire_eq : after.memory 8=n+1+multiplierRemainingGates B bits
  pointer_eq : after.memory 12=G+3+3*multiplierRemainingGates B bits
  current_pointer_eq : after.memory 23=(multiplierTables bits T O).1
  spare_pointer_eq : after.memory 31=(multiplierTables bits T O).2
  records_eq : ∀ i, i<3+3*multiplierRemainingGates B bits →
    (base.splice (BooleanCircuit.constantMultiplier B bits.reverse).chain wiring).1.ramWords[
      base.ramWords.length+i]? = some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory ((multiplierTables bits T O).1+i.val)=
    ((base.splice (BooleanCircuit.constantMultiplier B bits.reverse).chain wiring).2
      ((BooleanCircuit.constantMultiplier B bits.reverse).outputs i)).val
  input_table_eq : ∀ i : Fin B, after.memory (L+i.val)=(wiring i).val
  bits_table_eq : ∀ i : Fin bits.length, after.memory (A+i.val)=bits[i.val].toNat
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  metadata_eq : ∀ i∈[18,19,20,30], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉constantMultiplierScratch → (i<G ∨ G+3+3*multiplierRemainingGates B bits ≤ i) →
    (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) → after.memory i=before.memory i

end Autoformalization.ReLUQuadrature
