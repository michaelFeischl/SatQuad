module

public import Autoformalization.ReLUQuadrature.MachineComparatorLoop

/-! Complete execution of the literal source strict-comparator generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The actual false base gate and decrement constant are initialized even at width zero. -/
theorem machineSteps_comparator_init (tail : Program) (o : Oracle) (s : MachineState) (cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hheap : 32 ≤ s.memory 12)
    (hG : s.memory 12+3 ≤ cap) (hn : s.memory 8+1 ≤ cap) :
    ∃ r, machineSteps (comparatorMachinePrefix++tail) o 13 s=some r ∧
      r.pc=13 ∧ r.halted=false ∧ r.memory 4=s.memory 4 ∧ r.memory 5=s.memory 5 ∧
      r.memory 7=s.memory 7 ∧ r.memory 8=s.memory 8+1 ∧ r.memory 12=s.memory 12+3 ∧
      r.memory 21=s.memory 8 ∧ r.memory 22=1 ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      (∀ i, i ∉ comparatorScratch → r.memory i=storeWordsMemory s.memory (s.memory 12) [0,0,0] i) ∧
      r.elapsed ≤ s.elapsed+300*wordLength cap := by
  let init := comparatorInitResult s
  let localFrame := {init with pc:=0}
  let body := appendGateResult localFrame (s.memory 8) (s.memory 12) ⟨0,0,0⟩
  let afterOne := comparatorLoopHeader++relocateProgram 19 compareCellPrefix++comparatorFooter++tail
  have hsetup : machineSteps (comparatorMachinePrefix++tail) o 5 s=some init := by
    simpa only [afterOne,comparatorMachinePrefix,comparatorBeforeCell,comparatorBeforeLoop,List.append_assoc] using
      machineSteps_comparator_setup (relocateProgram 5 appendGatePrefix++comparatorOne++afterOne) o s hp hh
  have hr := machineSteps_appendGate_from_state [] o localFrame rfl hh rfl hheap
  change machineSteps appendGatePrefix o 7 localFrame=some body at hr
  obtain ⟨elapsed,hrel,hrelCost⟩ := machineSteps_relocate comparatorInitSetup appendGatePrefix
    (comparatorOne++afterOne) 5 rfl o 7 localFrame body hr init.elapsed
  have he : localFrame.relocate 5 init.elapsed=init := rfl
  rw [he] at hrel
  let gate := body.relocate 5 elapsed
  have hgate : machineSteps (comparatorMachinePrefix++tail) o 7 init=some gate := by
    simpa only [afterOne,comparatorMachinePrefix,comparatorBeforeCell,comparatorBeforeLoop,List.append_assoc] using hrel
  obtain ⟨hpc,hh',h8,h12,_,_,_,_,_,_,htime⟩ :=
    appendGateResult_frame localFrame (s.memory 8) (s.memory 12) hheap ⟨0,0,0⟩
  have hgatepc : gate.pc=12 := by change 5+body.pc=12; change body.pc=7 at hpc; omega
  let result := {gate.write 22 1 with pc:=13,elapsed:=gate.elapsed+16}
  have hone : machineSteps (comparatorMachinePrefix++tail) o 1 gate=some result := by
    simpa only [afterOne,comparatorMachinePrefix,comparatorBeforeCell,comparatorBeforeLoop,List.append_assoc] using
      machineSteps_comparator_one (comparatorInitSetup++relocateProgram 5 appendGatePrefix) afterOne
        (by decide) o gate hgatepc hh'
  have hlow (i : ℕ) (hlo : i<32) (h8 : i≠8) (h9 : i≠9) (h10 : i≠10)
      (h11 : i≠11) (h12 : i≠12) (h14 : i≠14) : body.memory i=localFrame.memory i := by
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14,
      storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  refine ⟨result,?_,rfl,hh',?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change machineSteps (comparatorMachinePrefix++tail) o (5+(7+1)) s=_
    rw [machineSteps_add,hsetup,Option.bind_some,machineSteps_add,hgate,Option.bind_some]
    exact hone
  · exact hlow 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hlow 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hlow 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h8
  · exact h12
  · exact hlow 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi
    simp only [comparatorScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    obtain ⟨_,_,_,h8,h9,h10,h11,h12,h14,h21,h22,_,_,_,_,_,_⟩ := hi
    simp only [result,MachineState.write,h22,↓reduceIte]
    change body.memory i=_
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [localFrame,init,comparatorInitResult,MachineState.write,h9,h10,h11,h14,h21]
  · have hw := wordLength_mono (show s.memory 8 ≤ cap by omega)
    have hW := wordLength_pos cap
    have hc := appendGateCost_le (s.memory 8) (s.memory 12) ⟨0,0,0⟩ cap
      (by omega) (by omega) (by simp) (by simp) (by simp)
    change elapsed+init.elapsed ≤ init.elapsed+body.elapsed+7*(3*wordLength 5) at hrelCost
    change body.elapsed=init.elapsed+appendGateCost (s.memory 8) (s.memory 12) ⟨0,0,0⟩ at htime
    rw [show wordLength 5=3 from rfl] at hrelCost
    change elapsed+16 ≤ _
    dsimp only [init,comparatorInitResult] at hrelCost htime
    omega

def comparatorWords (k n : ℕ) (left right : Fin k → ℕ) : List ℕ :=
  [0,0,0]++compareWordRecords k (n+1) left right n

theorem comparatorWords_length (k n : ℕ) (left right : Fin k → ℕ) :
    (comparatorWords k n left right).length=3+51*k := by
  simp [comparatorWords,compareWordRecords_length]
  omega

structure ComparatorPost (before after : MachineState) (k L R G n : ℕ)
    (left right : Fin k → ℕ) : Prop where
  pc_eq : after.pc=217
  halted_eq : after.halted=false
  left_eq : after.memory 4=L
  right_eq : after.memory 5=R
  count_eq : after.memory 7=0
  wire_eq : after.memory 8=n+1+17*k
  pointer_eq : after.memory 12=G+3+51*k
  output_eq : after.memory 21=n+17*k
  one_eq : after.memory 22=1
  records_eq : ∀ i (hi : i<(comparatorWords k n left right).length),
    after.memory (G+i)=(comparatorWords k n left right)[i]
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_buffer_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i ∉ comparatorScratch → (i<G ∨ G+3+51*k ≤ i) → after.memory i=before.memory i

/-- Generate every source comparison gate from two actual MSB-first input-reference tables. -/
theorem machineSteps_comparator (tail : Program) (o : Oracle) (s : MachineState)
    (k L R G n cap : ℕ) (left right : Fin k → ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h4 : s.memory 4=L+k) (h5 : s.memory 5=R+k)
    (h7 : s.memory 7=k) (h8 : s.memory 8=n) (h12 : s.memory 12=G)
    (hL : 32 ≤ L) (hR : 32 ≤ R) (hG : 32 ≤ G) (hLG : L+k ≤ G) (hRG : R+k ≤ G)
    (hGC : G+3+51*k ≤ cap) (hnC : n+1+17*k ≤ cap)
    (hleft : ∀ i : Fin k, s.memory (L+i.val)=left i)
    (hright : ∀ i : Fin k, s.memory (R+i.val)=right i)
    (hleftC : ∀ i, left i ≤ cap) (hrightC : ∀ i, right i ≤ cap) :
    ∃ r, machineSteps (comparatorMachinePrefix++tail) o (204*k+14) s=some r ∧
      ComparatorPost s r k L R G n left right ∧
      r.elapsed ≤ s.elapsed+26000*(k+1)*wordLength cap := by
  obtain ⟨z,hz,zpc,zh,z4,z5,z7,z8,z12,z21,z22,zi,za,zo,zq,zqs,zmem,zcost⟩ :=
    machineSteps_comparator_init tail o s cap hp hh (by omega) (by omega) (by omega)
  have zleft (i : Fin k) : z.memory (L+i.val)=left i := by
    rw [zmem _ (not_mem_comparatorScratch _ (by omega)),h12,
      storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
    exact hleft i
  have zright (i : Fin k) : z.memory (R+i.val)=right i := by
    rw [zmem _ (not_mem_comparatorScratch _ (by omega)),h12,
      storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
    exact hright i
  obtain ⟨mid,hm,low,hmcost⟩ := machineSteps_comparator_partial tail o k 0 L R (G+3) (n+1) cap
    left right n z zpc zh z22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hL hR (by omega) (by omega) (by omega) hGC hnC (by omega) zleft zright hleftC hrightC (by omega)
  let result := {mid with pc:=217,elapsed:=mid.elapsed+22}
  have hexit : machineSteps (comparatorMachinePrefix++tail) o 1 mid=some result := by
    simpa only [comparatorMachinePrefix,comparatorBeforeCell,List.append_assoc] using
      machineSteps_comparator_zero comparatorBeforeLoop (relocateProgram 19 compareCellPrefix++comparatorFooter++tail)
        comparatorBeforeLoop_length o mid low.pc_eq low.halted_eq low.count_eq
  refine ⟨result,?_,?_,?_⟩
  · rw [show 204*k+14=13+(204*k+1) by omega,machineSteps_add,hz,Option.bind_some,
      machineSteps_add,hm,Option.bind_some]
    exact hexit
  · refine ⟨rfl,low.halted_eq,low.left_eq,low.right_eq,low.count_eq,low.wire_eq,low.pointer_eq,
      ?_,low.one_eq,?_,low.input_eq.trans zi,low.answer_eq.trans za,low.output_eq.trans zo,
      low.query_eq.trans zq,low.history_eq.trans zqs,?_⟩
    · change mid.memory 21=_
      rw [low.carry_eq]
      unfold compareCarryIndex
      split <;> omega
    · intro i hi
      change mid.memory (G+i)=_
      simp only [comparatorWords,List.length_append,List.length_cons,List.length_nil,compareWordRecords_length] at hi ⊢
      by_cases hsmall : i<3
      · rw [List.getElem_append_left (show i<([0,0,0] : List ℕ).length from hsmall),
          low.memory_eq _ (not_mem_comparatorScratch _ (by omega)) (Or.inl (by omega)),
          zmem _ (not_mem_comparatorScratch _ (by omega)),h12]
        exact storeWordsMemory_get s.memory G [0,0,0] ⟨i,hsmall⟩
      · rw [List.getElem_append_right (by simp; omega)]
        have he := low.records_eq (i-3) (by rw [compareWordRecords_length]; omega)
        have haddr : G+3+(i-3)=G+i := by omega
        rw [haddr] at he
        exact he
    · intro i hi hout
      change mid.memory i=s.memory i
      rw [low.memory_eq i hi (by omega),zmem i hi,h12,
        storeWordsMemory_outside _ _ _ _ (by simp; omega)]
  · have hW := wordLength_pos cap
    change mid.elapsed+22 ≤ _
    nlinarith only [zcost,hmcost,hW,Nat.zero_le (k*wordLength cap)]

/-- The actual output and every emitted word refine the existing strict comparator source circuit. -/
theorem machineSteps_comparator_splice (tail : Program) (o : Oracle) {m n : ℕ}
    (base : GateChain m n) (k L R G cap : ℕ) (wiring : Fin (k+k) → Fin n) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (h4 : s.memory 4=L+k) (h5 : s.memory 5=R+k)
    (h7 : s.memory 7=k) (h8 : s.memory 8=n) (h12 : s.memory 12=G)
    (hL : 32 ≤ L) (hR : 32 ≤ R) (hG : 32 ≤ G) (hLG : L+k ≤ G) (hRG : R+k ≤ G)
    (hGC : G+3+51*k ≤ cap) (hnC : n+1+17*k ≤ cap)
    (hleft : ∀ i : Fin k, s.memory (L+i.val)=(wiring (i.castAdd k)).val)
    (hright : ∀ i : Fin k, s.memory (R+i.val)=(wiring (i.natAdd k)).val) :
    ∃ r, machineSteps (comparatorMachinePrefix++tail) o (204*k+14) s=some r ∧
      ComparatorPost s r k L R G n (fun i => (wiring (i.castAdd k)).val) (fun i => (wiring (i.natAdd k)).val) ∧
      r.elapsed ≤ s.elapsed+26000*(k+1)*wordLength cap ∧
      (∀ i, i<3+51*k → (base.splice (BooleanCircuit.lessThanCircuit k).chain wiring).1.ramWords[
        base.ramWords.length+i]? = some (r.memory (G+i))) ∧
      r.memory 21=((base.splice (BooleanCircuit.lessThanCircuit k).chain wiring).2
        ((BooleanCircuit.lessThanCircuit k).outputs 0)).val := by
  have hc (i : Fin (k+k)) : (wiring i).val ≤ cap := by have h := (wiring i).isLt; omega
  obtain ⟨r,hr,post,hcost⟩ := machineSteps_comparator tail o s k L R G n cap
    (fun i => (wiring (i.castAdd k)).val) (fun i => (wiring (i.natAdd k)).val)
    hp hh h4 h5 h7 h8 h12 hL hR hG hLG hRG hGC hnC hleft hright (fun i => hc _) (fun i => hc _)
  refine ⟨r,hr,post,hcost,?_,?_⟩
  · intro i hi
    rw [GateChain.splice_lessThanCircuit_ramWords]
    change (base.ramWords++comparatorWords k n (fun j => (wiring (j.castAdd k)).val)
      (fun j => (wiring (j.natAdd k)).val))[base.ramWords.length+i]?=_
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    have hb : i<(comparatorWords k n (fun j => (wiring (j.castAdd k)).val)
        (fun j => (wiring (j.natAdd k)).val)).length := by rw [comparatorWords_length]; exact hi
    rw [List.getElem?_eq_getElem hb,post.records_eq i hb]
  · rw [post.output_eq,GateChain.splice_lessThanCircuit_output]

end Autoformalization.ReLUQuadrature
