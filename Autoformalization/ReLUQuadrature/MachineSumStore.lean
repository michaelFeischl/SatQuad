module

public import Autoformalization.ReLUQuadrature.MachineSumStoreSteps
import Mathlib.Tactic.ClearExcept

/-! Actual tail-first source summation and physical output transfer into the affine layer buffer. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure SumStorePost {m N n B : ℕ} (before after : MachineState)
    (base : GateChain m N) (wiring : Fin (n*B) → Fin N) (L T O G D : ℕ) : Prop where
  pc_eq : after.pc=261
  halted_eq : after.halted=false
  wire_eq : after.memory 8=N+(BooleanCircuit.sumWords n B).gateCount
  gate_pointer_eq : after.memory 12=G+3*(BooleanCircuit.sumWords n B).gateCount
  destination_end_eq : after.memory 6=D+B
  records_eq : ∀ i, i < 3*(BooleanCircuit.sumWords n B).gateCount →
    (base.splice (BooleanCircuit.sumWords n B).chain wiring).1.ramWords[base.ramWords.length+i]?=
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory (D+i.val)=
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
    (i < G ∨ G+3*(BooleanCircuit.sumWords n B).gateCount  ≤  i) →
    (i < T ∨ T+B ≤ i) → (i < O ∨ O+B ≤ i) → (i < D ∨ D+B ≤ i) → after.memory i=before.memory i

/-- The final source word is copied from the actual selected accumulator, not a guessed table. -/
theorem machineSteps_sumStore (tail : Program) (o : Oracle) {m N : ℕ} (base : GateChain m N)
    (n B : ℕ) (wiring : Fin (n*B) → Fin N) (s : MachineState) (L T O G D cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hn : s.memory 18=n) (hL : s.memory 19=L)
    (hB : s.memory 20=B) (hT : s.memory 23=T) (hO : s.memory 31=O)
    (hN : s.memory 8=N) (hG : s.memory 12=G) (hD : s.memory 3=D)
    (hDb : 32 ≤ D) (hLbase : 32 ≤ L) (hTbase : 32 ≤ T) (hObase : 32 ≤ O)
    (hDL : D+B ≤ L) (hDT : D+B ≤ T) (hDO : D+B ≤ O)
    (hLG : L+n*B ≤ G) (hTG : T+B ≤ G) (hOG : O+B ≤ G)
    (hTL : T+B ≤ L ∨ L+n*B ≤ T)
    (hOL : O+B ≤ L ∨ L+n*B ≤ O) (hOT : O+B ≤ T ∨ T+B ≤ O)
    (hGC : G+3*(BooleanCircuit.sumWords n B).gateCount  ≤  cap)
    (hNC : N+(BooleanCircuit.sumWords n B).gateCount  ≤  cap)
    (hinputs : ∀ i : Fin (n*B), s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (sumStorePrefix++tail) o (sumWordsMachineFuel n B+7*B+5) s=some result ∧
      SumStorePost s result base wiring L T O G D ∧
      result.elapsed ≤ s.elapsed+500000*(n+1)*(B+1)*wordLength cap := by
  obtain ⟨sum,hsum,post,sumCost⟩ := machineSteps_sumWords
    (sumStoreCopySetup++relocateProgram 253 copyWordsPrefix++tail) o base n B wiring s L T O G cap
    hp hh hn hL hB hT hO hN hG hLbase hTbase hObase hLG hTG hOG hTL hOL hOT hGC hNC hinputs
  have spcases : sum.memory 23=T ∨ sum.memory 23=O := by
    rw [post.current_eq]
    exact sumWordsFinalTables_cases n B T O
  have spbase : 32 ≤ sum.memory 23 := by rcases spcases with h|h  <;> omega
  have spcap : sum.memory 23+B ≤ cap := by rcases spcases with h|h  <;> omega
  have spdest : D ≤ sum.memory 23 := by rcases spcases with h|h  <;> omega
  have sumB : sum.memory 20=B := (post.metadata_eq 20 (by simp)).trans hB
  have sumD : sum.memory 3=D := (post.headers_eq ⟨3,by decide⟩).trans hD
  let setup := sumStoreCopySetupResult sum
  let localFrame := {setup with pc:=0,elapsed:=0}
  let values : List ℕ := List.ofFn fun i : Fin B =>
    ((base.splice (BooleanCircuit.sumWords n B).chain wiring).2 ((BooleanCircuit.sumWords n B).outputs i)).val
  have vl : values.length=B := List.length_ofFn
  have vcap : ∀ v∈values, v ≤ cap := by
    intro v hv
    simp only [values,List.mem_ofFn] at hv
    obtain ⟨i,rfl⟩ := hv
    exact (Nat.le_of_lt (((base.splice (BooleanCircuit.sumWords n B).chain wiring).2
      ((BooleanCircuit.sumWords n B).outputs i)).isLt)).trans hNC
  have lmem (a : ℕ) (ha : a≠4) (hb : a≠5) (hc : a≠6) : localFrame.memory a=sum.memory a :=
    sumStoreCopySetup_memory sum a ha hb hc
  have inputCopy : ∀ i : Fin values.length, localFrame.memory (sum.memory 23+i.val)=values[i] := by
    intro i
    rw [lmem _ (by omega) (by omega) (by omega)]
    simpa only [values,List.getElem_ofFn,Fin.getElem_fin] using post.outputs_eq ⟨i.val,by simpa only [vl] using i.isLt⟩
  obtain ⟨r,hr,rpc,rhh,r4,r5,r6,r7,rcells,rframe,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_copyWords [] o localFrame values (sum.memory 23) D cap rfl post.halted_eq
      (by change sum.memory 20=values.length; rw [sumB,vl]) rfl (by exact sumD)
      spbase hDb (by rw [vl]; exact spcap) (by rw [vl]; omega) vcap inputCopy (Or.inl spdest)
  simp only [List.append_nil] at hr
  rw [vl] at hr r5 r6 rcost
  obtain ⟨elapsed,hrel,hrelcost⟩ := machineSteps_relocate sumStoreBeforeCopy copyWordsPrefix tail 253
    sumStoreBeforeCopy_length o (7*B+2) localFrame r hr setup.elapsed
  have hentry : localFrame.relocate 253 setup.elapsed=setup := rfl
  rw [hentry] at hrel
  let result := r.relocate 253 elapsed
  have keep (a : ℕ) (ha : a≠4) (hb : a≠5) (hc : a≠6) (hd : a≠7) (he : a≠9)
      (hout : a < D ∨ D+B ≤ a) : result.memory a=sum.memory a := by
    change r.memory a=_
    rw [rframe a ha hb hc hd he (by simpa only [vl] using hout),lmem a ha hb hc]
  refine ⟨result,?_,?_,?_⟩
  · have hs : machineSteps (sumStorePrefix++tail) o (sumWordsMachineFuel n B) s=some sum := by
      simpa only [sumStorePrefix,sumStoreBeforeCopy,List.append_assoc] using hsum
    have prep := machineSteps_sumStore_copySetup sumWordsMachinePrefix (relocateProgram 253 copyWordsPrefix++tail)
      sumWordsMachinePrefix_length o sum post.pc_eq post.halted_eq
    have prep' : machineSteps (sumStorePrefix++tail) o 3 sum=some setup := by
      simpa only [sumStorePrefix,sumStoreBeforeCopy,List.append_assoc] using prep
    rw [show sumWordsMachineFuel n B+7*B+5=sumWordsMachineFuel n B+(3+(7*B+2)) by omega,
      machineSteps_add,hs,Option.bind_some,machineSteps_add,prep',Option.bind_some]
    exact hrel
  · refine ⟨?_,rhh,?_,?_,r6,?_,?_,?_,?_,?_,ri.trans post.input_eq,ra.trans post.answer_eq,
      ro.trans post.output_eq,rq.trans post.query_eq,rhist.trans post.history_eq,?_⟩
    · change 253+r.pc=261; omega
    · rw [keep 8 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
      exact post.wire_eq
    · rw [keep 12 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
      exact post.gate_pointer_eq
    · intro i hi
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))]
      exact post.records_eq i hi
    · intro i
      simpa only [values,List.getElem_ofFn,Fin.getElem_fin,result,MachineState.relocate] using rcells ⟨i.val,by rw [vl]; exact i.isLt⟩
    · intro i
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))]
      exact post.input_table_eq i
    · intro i
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
      exact post.headers_eq i
    · intro i hi
      have hi' : i=18 ∨ i=19 ∨ i=20 ∨ i=30 := by simpa using hi
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
      exact post.metadata_eq i hi
    · intro i his hrec ht ho hd
      have hlow : i≠4 ∧ i≠5 ∧ i≠6 ∧ i≠7 ∧ i≠9 := by
        clear * - his
        simp only [sumWordsScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at his
        tauto
      rw [keep _ hlow.1 hlow.2.1 hlow.2.2.1 hlow.2.2.2.1 hlow.2.2.2.2 hd]
      exact post.memory_eq i his hrec ht ho
  · have W := wordLength_pos cap
    have WB := wordLength_mono (show B ≤ cap by clear * - spcap; omega)
    have WS := wordLength_mono (show sum.memory 23 ≤ cap by clear * - spcap; omega)
    have WD := wordLength_mono (show D ≤ cap by clear * - spcap spdest; omega)
    have prepCost : setup.elapsed ≤ sum.elapsed+78*wordLength cap := by
      change sum.elapsed+75+wordLength (sum.memory 20)+wordLength (sum.memory 23)+wordLength (sum.memory 3) ≤ _
      rw [sumB,sumD]
      clear * - W WB WS WD
      omega
    change r.elapsed ≤ 0+200*(B+1)*wordLength cap at rcost
    change elapsed+0 ≤ setup.elapsed+r.elapsed+(7*B+2)*(3*wordLength 253) at hrelcost
    rw [show wordLength 253=8 from rfl] at hrelcost
    change elapsed ≤ _
    have scale := Nat.mul_le_mul_left (B+1) W
    nlinarith only [sumCost,prepCost,rcost,hrelcost,scale,W,Nat.zero_le (n*(B+1)*wordLength cap)]

end Autoformalization.ReLUQuadrature
