module

public import Autoformalization.ReLUQuadrature.MachineComparatorMemory

/-! Actual low-first iteration and complete finite traversal of the source comparator cells. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_comparator_iteration (tail : Program) (o : Oracle) (s : MachineState) (cap : ℕ)
    (hp : s.pc=13) (hh : s.halted=false) (hone : s.memory 22=1) (hc : s.memory 7≠0)
    (hcC : s.memory 7 ≤ cap) (hL : 33 ≤ s.memory 4) (hR : 33 ≤ s.memory 5)
    (hLC : s.memory 4 ≤ cap) (hRC : s.memory 5 ≤ cap)
    (hheap : 32 ≤ s.memory 12) (hG : s.memory 12+51 ≤ cap) (hn : s.memory 8+17 ≤ cap)
    (ha : s.memory (s.memory 4-1) ≤ cap) (hb : s.memory (s.memory 5-1) ≤ cap)
    (hcarry : s.memory 21 ≤ cap) :
    ∃ r, machineSteps (comparatorMachinePrefix++tail) o 204 s=some r ∧
      ComparatorIterationPost s r ∧ r.elapsed ≤ s.elapsed+25000*wordLength cap := by
  let prepared := comparatorPrepareResult s
  let localFrame := {prepared with pc:=0,elapsed:=0}
  have hprepare : machineSteps (comparatorMachinePrefix++tail) o 6 s=some prepared := by
    simpa only [comparatorMachinePrefix,comparatorBeforeCell,List.append_assoc] using
      machineSteps_comparator_prepare comparatorBeforeLoop (relocateProgram 19 compareCellPrefix++comparatorFooter++tail)
        comparatorBeforeLoop_length o s hp hh hc hone hL hR
  have hi : ∀ i : Fin 3, localFrame.memory (24+i.val) ≤ cap := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hcarry
  obtain ⟨r,hr,post,rcost⟩ := machineSteps_compareCell [] o localFrame cap rfl hh hheap hG hn hi
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hrel,hrelCost⟩ := machineSteps_relocate comparatorBeforeCell compareCellPrefix
    (comparatorFooter++tail) 19 comparatorBeforeCell_length o 195 localFrame r hr prepared.elapsed
  have hentry : localFrame.relocate 19 prepared.elapsed=prepared := rfl
  rw [hentry] at hrel
  let actual := r.relocate 19 elapsed
  have hcell : machineSteps (comparatorMachinePrefix++tail) o 195 prepared=some actual := by
    simpa only [comparatorMachinePrefix,List.append_assoc] using hrel
  have hpc : actual.pc=214 := by change 19+r.pc=214; rw [post.pc_eq]
  have h22 : actual.memory 22=1 := post.decrement_eq.trans hone
  have h7 : actual.memory 7=s.memory 7 :=
    post.outside 7 (by decide) (Or.inl (by change 7<s.memory 12; omega))
  have h4 : actual.memory 4=s.memory 4-1 :=
    post.outside 4 (by decide) (Or.inl (by change 4<s.memory 12; omega))
  have h5 : actual.memory 5=s.memory 5-1 :=
    post.outside 5 (by decide) (Or.inl (by change 5<s.memory 12; omega))
  have h8 : actual.memory 8=s.memory 8+17 := post.wire_eq
  have h12 : actual.memory 12=s.memory 12+51 := post.pointer_eq
  have h29 : actual.memory 29=s.memory 8+16 := post.carry_eq
  let result := comparatorFooterResult actual
  have hfooter : machineSteps (comparatorMachinePrefix++tail) o 3 actual=some result := by
    exact machineSteps_comparator_footer (comparatorBeforeCell++relocateProgram 19 compareCellPrefix)
      tail (by simp [comparatorBeforeCell_length,compareCellPrefix_length]) o actual hpc post.halted_eq h22
  have hmem (i : ℕ) (hi : i ∉ comparatorScratch) :
      result.memory i=storeWordsMemory s.memory (s.memory 12) (comparatorIterationWords s) i := by
    have hcell := comparatorScratch_not_mem_cell i hi
    have hn := hi
    simp only [comparatorScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    obtain ⟨h4,h5,h7,_,_,_,_,_,_,h21,_,h24,h25,h26,_,_,_⟩ := hn
    simp only [result,comparatorFooterResult,MachineState.write,h7,h21,↓reduceIte]
    change r.memory i=_
    rw [post.memory_eq i hcell]
    change storeWordsMemory prepared.memory (s.memory 12) (compareCellWords (comparatorPrepareResult s)) i=_
    rw [comparatorPrepareResult_words]
    apply storeWordsMemory_congr_at
    exact comparatorPrepareResult_memory s i h4 h5 h24 h25 h26
  refine ⟨result,?_,?_,?_⟩
  · change machineSteps (comparatorMachinePrefix++tail) o (6+(195+3)) s=_
    rw [machineSteps_add,hprepare,Option.bind_some,machineSteps_add,hcell,Option.bind_some]
    exact hfooter
  · refine ⟨rfl,post.halted_eq,?_,?_,?_,?_,?_,?_,?_,
      post.input_eq,post.answer_eq,post.output_eq,post.query_eq,post.history_eq,hmem⟩
    · simpa [result,comparatorFooterResult,MachineState.write] using h4
    · simpa [result,comparatorFooterResult,MachineState.write] using h5
    · simp [result,comparatorFooterResult,MachineState.write,h7]
    · simpa [result,comparatorFooterResult,MachineState.write] using h8
    · simpa [result,comparatorFooterResult,MachineState.write] using h12
    · simp [result,comparatorFooterResult,MachineState.write,h29]
    · simpa [result,comparatorFooterResult,MachineState.write] using h22
  · have hW := wordLength_pos cap
    have hcW := wordLength_mono hcC
    have hLW := wordLength_mono hLC
    have hRW := wordLength_mono hRC
    have hlW := wordLength_mono (show s.memory 4-1 ≤ cap by omega)
    have hrW := wordLength_mono (show s.memory 5-1 ≤ cap by omega)
    have haW := wordLength_mono ha
    have hbW := wordLength_mono hb
    have hcarryW := wordLength_mono hcarry
    have hprepareCost : comparatorPrepareCost s ≤ 134*wordLength cap := by
      unfold comparatorPrepareCost
      omega
    have h29W := wordLength_mono (show actual.memory 29 ≤ cap by omega)
    have hfooterCost : comparatorFooterCost actual ≤ 82*wordLength cap := by
      unfold comparatorFooterCost
      rw [h7]
      omega
    change r.elapsed ≤ 0+20000*wordLength cap at rcost
    change elapsed+0 ≤ s.elapsed+comparatorPrepareCost s+r.elapsed+195*(3*wordLength 19) at hrelCost
    rw [show wordLength 19=5 from rfl] at hrelCost
    change elapsed+comparatorFooterCost actual ≤ _
    omega

theorem compareCarryIndex_le (k n carry cap : ℕ) (hn : n+17*k ≤ cap) (hc : carry ≤ cap) :
    compareCarryIndex k n carry ≤ cap := by
  unfold compareCarryIndex
  split <;> omega

/-- Process exactly k cells; both actual input tables are read-only and may overlap. -/
theorem machineSteps_comparator_partial (tail : Program) (o : Oracle) (k extra L R G n cap : ℕ)
    (left right : Fin k → ℕ) (carry : ℕ) (s : MachineState)
    (hp : s.pc=13) (hh : s.halted=false) (hone : s.memory 22=1)
    (h4 : s.memory 4=L+k) (h5 : s.memory 5=R+k) (h7 : s.memory 7=k+extra)
    (h8 : s.memory 8=n) (h12 : s.memory 12=G) (h21 : s.memory 21=carry)
    (hL : 32 ≤ L) (hR : 32 ≤ R) (hG : 32 ≤ G) (hLG : L+k ≤ G) (hRG : R+k ≤ G)
    (hGC : G+51*k ≤ cap) (hnC : n+17*k ≤ cap) (hcount : k+extra ≤ cap)
    (hleft : ∀ i : Fin k, s.memory (L+i.val)=left i)
    (hright : ∀ i : Fin k, s.memory (R+i.val)=right i)
    (hleftC : ∀ i, left i ≤ cap) (hrightC : ∀ i, right i ≤ cap) (hcarryC : carry ≤ cap) :
    ∃ r, machineSteps (comparatorMachinePrefix++tail) o (204*k) s=some r ∧
      ComparatorPartialPost s r k extra L R G n left right carry ∧
      r.elapsed ≤ s.elapsed+25000*k*wordLength cap := by
  induction k generalizing extra L R s with
  | zero =>
    refine ⟨s,rfl,?_,by simp⟩
    refine ⟨hp,hh,?_,?_,?_,?_,?_,h21,hone,?_,rfl,rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
    · simpa using h4
    · simpa using h5
    · simpa using h7
    · simpa using h8
    · simpa using h12
    · intro i hi
      simp only [compareWordRecords_length,Nat.mul_zero,Nat.not_lt_zero] at hi
  | succ k ih =>
    obtain ⟨mid,hm,low,hmcost⟩ := ih (extra+1) (L+1) (R+1)
      (fun i => left i.succ) (fun i => right i.succ) s hp hh hone
      (by omega) (by omega) (by omega) h8 h12 h21 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by intro i; simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hleft i.succ)
      (by intro i; simpa only [Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hright i.succ)
      (fun i => hleftC i.succ) (fun i => hrightC i.succ)
    have hheadL : mid.memory L=left 0 := by
      rw [low.memory_eq L (not_mem_comparatorScratch L hL) (Or.inl (by omega))]
      simpa using hleft 0
    have hheadR : mid.memory R=right 0 := by
      rw [low.memory_eq R (not_mem_comparatorScratch R hR) (Or.inl (by omega))]
      simpa using hright 0
    have hloadL : mid.memory (mid.memory 4-1)=left 0 := by rw [low.left_eq,Nat.add_sub_cancel,hheadL]
    have hloadR : mid.memory (mid.memory 5-1)=right 0 := by rw [low.right_eq,Nat.add_sub_cancel,hheadR]
    obtain ⟨r,hr,step,hrcost⟩ := machineSteps_comparator_iteration tail o mid cap low.pc_eq low.halted_eq
      low.one_eq (by rw [low.count_eq]; omega) (by rw [low.count_eq]; omega)
      (by rw [low.left_eq]; omega) (by rw [low.right_eq]; omega)
      (by rw [low.left_eq]; omega) (by rw [low.right_eq]; omega)
      (by rw [low.pointer_eq]; omega) (by rw [low.pointer_eq]; omega) (by rw [low.wire_eq]; omega)
      (by rw [hloadL]; exact hleftC 0) (by rw [hloadR]; exact hrightC 0)
      (by rw [low.carry_eq]; exact compareCarryIndex_le k n carry cap (by omega) hcarryC)
    refine ⟨r,?_,low.succ step hG hheadL hheadR,?_⟩
    · rw [Nat.mul_succ,machineSteps_add,hm,Option.bind_some]
      exact hr
    · calc
        r.elapsed ≤ mid.elapsed+25000*wordLength cap := hrcost
        _ ≤ (s.elapsed+25000*k*wordLength cap)+25000*wordLength cap := Nat.add_le_add_right hmcost _
        _ = s.elapsed+25000*(k+1)*wordLength cap := by ring

end Autoformalization.ReLUQuadrature
