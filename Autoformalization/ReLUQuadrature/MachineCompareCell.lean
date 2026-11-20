module

public import Autoformalization.ReLUQuadrature.MachineCompareCellSteps
public import Autoformalization.ReLUQuadrature.ComparatorGateRecords

/-! Actual one-bit strict-comparison source generation: NOT followed by the original full adder. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def compareCellWords (s : MachineState) : List ℕ :=
  (BooleanCircuit.headCompareCell.chain.spliceRecords (s.memory 8)
    ![s.memory 24,s.memory 25,s.memory 26]).flatMap GateRecord.words

theorem compareCellWords_length (s : MachineState) : (compareCellWords s).length=51 := by
  have h (rs : List GateRecord) : (rs.flatMap GateRecord.words).length=3*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [List.flatMap_cons,GateRecord.words_length,ih]; omega
  rw [compareCellWords,h,GateChain.spliceRecords_length]
  rfl

structure CompareCellPost (before after : MachineState) : Prop where
  pc_eq : after.pc=195
  halted_eq : after.halted=false
  wire_eq : after.memory 8=before.memory 8+17
  pointer_eq : after.memory 12=before.memory 12+51
  carry_eq : after.memory 29=before.memory 8+16
  decrement_eq : after.memory 22=before.memory 22
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i ∉ compareCellScratch →
    after.memory i=storeWordsMemory before.memory (before.memory 12) (compareCellWords before) i

/-- No input reference is assumed computed: the actual cells 24–26 are consumed by literal instructions. -/
theorem machineSteps_compareCell (tail : Program) (o : Oracle) (s : MachineState) (cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hheap : 32 ≤ s.memory 12)
    (hG : s.memory 12+51 ≤ cap) (hn : s.memory 8+17 ≤ cap)
    (hinputs : ∀ i : Fin 3, s.memory (24+i.val) ≤ cap) :
    ∃ result, machineSteps (compareCellPrefix++tail) o 195 s=some result ∧
      CompareCellPost s result ∧ result.elapsed ≤ s.elapsed+20000*wordLength cap := by
  obtain ⟨g,hg,gpc,gh,g8,g12,g24,g25,g26,gi,ga,go,gq,gqs,gmem,gcost⟩ :=
    machineSteps_compareCell_not tail o s cap hp hh hheap (by omega) (by omega) (hinputs 0)
  let localFrame := {g with pc:=0,elapsed:=0}
  have hi : ∀ i : Fin 3, localFrame.memory (24+i.val) ≤ cap := by
    intro i
    fin_cases i
    · change g.memory 24 ≤ cap
      rw [g24]; omega
    · change g.memory 25 ≤ cap
      rw [g25]; exact hinputs 1
    · change g.memory 26 ≤ cap
      rw [g26]; exact hinputs 2
  obtain ⟨r,hr,post,rcost⟩ := machineSteps_fullAdderTemplate [] o localFrame cap rfl gh
    (by change 32 ≤ g.memory 12; omega) (by change g.memory 12+48 ≤ cap; omega)
    (by change g.memory 8+16 ≤ cap; omega) hi
  simp only [List.append_nil] at hr
  let pre := compareCellSetup++relocateProgram 5 appendGatePrefix
  have hpre : pre.length=12 := by decide
  obtain ⟨elapsed,hrel,hrelCost⟩ := machineSteps_relocate pre fullAdderTemplatePrefix tail 12 hpre o
    183 localFrame r hr g.elapsed
  have he : localFrame.relocate 12 g.elapsed=g := by
    change {g with pc:=12}=g
    rw [← gpc]
  rw [he] at hrel
  let result := r.relocate 12 elapsed
  have hrun : machineSteps (compareCellPrefix++tail) o 183 g=some result := hrel
  have hw : fullAdderTemplateWords localFrame=
      (BooleanCircuit.fullAdder.chain.spliceRecords (s.memory 8+1)
        ![s.memory 8,s.memory 25,s.memory 26]).flatMap GateRecord.words := by
    unfold fullAdderTemplateWords
    change (BooleanCircuit.fullAdder.chain.spliceRecords (g.memory 8)
      (fun i => g.memory (24+i.val))).flatMap GateRecord.words=_
    rw [g8]
    have hm : (fun i : Fin 3 => g.memory (24+i.val))=![s.memory 8,s.memory 25,s.memory 26] := by
      funext i
      fin_cases i
      · exact g24
      · exact g25
      · exact g26
    rw [hm]
  have hwords : compareCellWords s=[1,s.memory 24,0]++fullAdderTemplateWords localFrame := by
    rw [compareCellWords,BooleanCircuit.headCompareCell_spliceRecords,List.flatMap_append,hw]
    rfl
  have hmem (i : ℕ) (hi : i ∉ compareCellScratch) :
      result.memory i=storeWordsMemory s.memory (s.memory 12) (compareCellWords s) i := by
    have hn := hi
    simp only [compareCellScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    obtain ⟨h8,h9,h10,h11,h12,h14,_,h27,h28,h29⟩ := hn
    change r.memory i=_
    rw [post.memory_eq i h8 h9 h10 h11 h12 h14 h27 h28 h29]
    change storeWordsMemory g.memory (g.memory 12) (fullAdderTemplateWords localFrame) i=_
    rw [g12,hwords]
    have hc := storeWordsMemory_congr_at g.memory
      (storeWordsMemory s.memory (s.memory 12) [1,s.memory 24,0])
      (s.memory 12+3) (fullAdderTemplateWords localFrame) i (gmem i hi)
    rw [hc]
    rw [storeWordsMemory_append]
    rfl
  refine ⟨result,?_,?_,?_⟩
  · change machineSteps (compareCellPrefix++tail) o (12+183) s=_
    rw [machineSteps_add,hg,Option.bind_some]
    exact hrun
  · refine ⟨?_,post.halted_eq,?_,?_,?_,?_,post.input_eq.trans gi,post.answer_eq.trans ga,
      post.output_eq.trans go,post.query_eq.trans gq,post.history_eq.trans gqs,hmem⟩
    · change 12+r.pc=195
      rw [post.pc_eq]
    · change r.memory 8=_
      rw [post.wire_eq]
      change g.memory 8+16=_
      omega
    · change r.memory 12=_
      rw [post.pointer_eq]
      change g.memory 12+48=_
      omega
    · change r.memory 29=_
      rw [post.carry_eq]
      change g.memory 8+15=_
      omega
    · rw [hmem 22 (by decide),storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  · have hc := wordLength_pos cap
    change r.elapsed ≤ 0+13000*wordLength cap at rcost
    change elapsed+0 ≤ g.elapsed+r.elapsed+183*(3*wordLength 12) at hrelCost
    rw [show wordLength 12=4 from rfl] at hrelCost
    change elapsed ≤ _
    omega

/-- Every actual record cell is exposed, not merely the final wire/carry count. -/
theorem CompareCellPost.heap {s r : MachineState} (h : CompareCellPost s r)
    (hheap : 32 ≤ s.memory 12) (i : Fin (compareCellWords s).length) :
    r.memory (s.memory 12+i.val)=(compareCellWords s)[i.val] := by
  rw [h.memory_eq _ (not_mem_compareCellScratch _ (by omega)),storeWordsMemory_get]

theorem CompareCellPost.outside {s r : MachineState} (h : CompareCellPost s r) (i : ℕ)
    (hi : i ∉ compareCellScratch) (hout : i<s.memory 12 ∨ s.memory 12+51 ≤ i) :
    r.memory i=s.memory i := by
  rw [h.memory_eq i hi,storeWordsMemory_outside _ _ _ _ (by simpa only [compareCellWords_length] using hout)]

/-- The physical cell words are exactly the new suffix of the existing source comparator cell. -/
theorem compareCellWords_splice {m n : ℕ} (base : GateChain m n) (wiring : Fin 3 → Fin n)
    (s : MachineState) (hn : s.memory 8=n)
    (hi : ∀ i : Fin 3, s.memory (24+i.val)=(wiring i).val) :
    base.ramWords++compareCellWords s=(base.splice BooleanCircuit.headCompareCell.chain wiring).1.ramWords := by
  unfold GateChain.ramWords compareCellWords
  rw [GateChain.splice_records,List.flatMap_append,hn]
  have hm : ![s.memory 24,s.memory 25,s.memory 26]=(fun i => (wiring i).val) := by
    funext i
    fin_cases i
    · exact hi 0
    · exact hi 1
    · exact hi 2
  rw [hm]

theorem CompareCellPost.splice_output {m n : ℕ} (base : GateChain m n) (wiring : Fin 3 → Fin n)
    {s r : MachineState} (h : CompareCellPost s r) (hn : s.memory 8=n) :
    r.memory 29=((base.splice BooleanCircuit.headCompareCell.chain wiring).2
      (BooleanCircuit.headCompareCell.outputs 0)).val := by
  rw [h.carry_eq,hn,GateChain.splice_wire_val,BooleanCircuit.headCompareCell_output_index]

/-- Source typing discharges every operand-reference cap for the actual fixed cell generator. -/
theorem machineSteps_compareCell_splice (tail : Program) (o : Oracle) {m n : ℕ}
    (base : GateChain m n) (wiring : Fin 3 → Fin n) (s : MachineState) (cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hn : s.memory 8=n)
    (hi : ∀ i : Fin 3, s.memory (24+i.val)=(wiring i).val)
    (hheap : 32 ≤ s.memory 12) (hG : s.memory 12+51 ≤ cap) (hnC : n+17 ≤ cap) :
    ∃ r, machineSteps (compareCellPrefix++tail) o 195 s=some r ∧ CompareCellPost s r ∧
      r.elapsed ≤ s.elapsed+20000*wordLength cap ∧
      base.ramWords++compareCellWords s=(base.splice BooleanCircuit.headCompareCell.chain wiring).1.ramWords ∧
      r.memory 29=((base.splice BooleanCircuit.headCompareCell.chain wiring).2
        (BooleanCircuit.headCompareCell.outputs 0)).val := by
  have hinputs (i : Fin 3) : s.memory (24+i.val) ≤ cap := by
    rw [hi i]
    have h := (wiring i).isLt
    omega
  obtain ⟨r,hr,post,hcost⟩ := machineSteps_compareCell tail o s cap hp hh hheap hG (by omega) hinputs
  exact ⟨r,hr,post,hcost,compareCellWords_splice base wiring s hn hi,post.splice_output base wiring hn⟩

end Autoformalization.ReLUQuadrature
