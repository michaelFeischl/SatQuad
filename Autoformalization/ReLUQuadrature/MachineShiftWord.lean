module

public import Autoformalization.ReLUQuadrature.MachineShiftWordSteps
public import Autoformalization.ReLUQuadrature.MultiplierGateRecords

/-! Overlap-safe forward shift of the actual previous-output table. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure ShiftWordLoopPost (before after : MachineState) (base : ℕ) (xs : List ℕ) (zeroWire : ℕ) : Prop where
  pc_eq : after.pc=24
  halted_eq : after.halted=false
  count_eq : after.memory 4=0
  pointer_eq : after.memory 5=base+xs.length
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a≠4 → a≠5 → a≠6 → a≠7 →
    after.memory a=storeWordsMemory before.memory base (xs++[zeroWire]) a

/-- The unread tail remains to the right of every write, so source and destination may coincide. -/
theorem machineSteps_shiftWord_loop (tail : Program) (o : Oracle) (s : MachineState)
    (base zeroWire cap : ℕ) (xs : List ℕ) (hp : s.pc=16) (hh : s.halted=false)
    (hc : s.memory 4=xs.length) (hptr : s.memory 5=base) (hone : s.memory 14=1)
    (hz : s.memory 21=zeroWire) (hb : 32 ≤ base) (hend : base+xs.length+1 ≤ cap)
    (hzero : zeroWire ≤ cap) (hvalues : ∀ v∈xs, v ≤ cap)
    (hram : ∀ i : Fin xs.length, s.memory (base+i.val+1)=xs[i.val]) :
    ∃ t, machineSteps (shiftWordPrefix++tail) o (7*xs.length+2) s=some t ∧
      ShiftWordLoopPost s t base xs zeroWire ∧
      t.elapsed ≤ s.elapsed+200*(xs.length+1)*wordLength cap := by
  induction xs generalizing s base with
  | nil =>
    have hc0 : s.memory 4=0 := hc
    refine ⟨shiftWordFinishResult s,machineSteps_shiftWord_finish tail o s hp hh hc0,?_,?_⟩
    · refine ⟨rfl,hh,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
      · simp [shiftWordFinishResult,MachineState.write,hptr,show (4:ℕ)≠base by omega,hc0]
      · simp [shiftWordFinishResult,MachineState.write,hptr,show (5:ℕ)≠base by omega]
      · intro a _ _ _ _
        simp [shiftWordFinishResult,MachineState.write,hptr,hz,storeWordsMemory]
    · have h1 := wordLength_mono (show base ≤ cap by omega)
      have h2 := wordLength_mono hzero
      have h3 := wordLength_pos cap
      simp only [shiftWordFinishResult,hptr,hz,List.length_nil]
      omega
  | cons v xs ih =>
    simp only [List.length_cons] at hc hend
    have hv : s.memory (base+1)=v := by simpa using hram ⟨0,by simp⟩
    let r := shiftWordIterationResult s
    have hr : machineSteps (shiftWordPrefix++tail) o 7 s=some r :=
      machineSteps_shiftWord_iteration tail o s hp hh (by simp only [hc]; omega)
        hone (by omega)
    have rcount : r.memory 4=xs.length := by
      simp [r,shiftWordIterationResult,MachineState.write,hc]
    have rptr : r.memory 5=base+1 := by simp [r,shiftWordIterationResult,MachineState.write,hptr]
    have rmem (a : ℕ) (h4 : a≠4) (h5 : a≠5) (h6 : a≠6) (h7 : a≠7) :
        r.memory a=if a=base then v else s.memory a := by
      simpa only [hptr,hv] using shiftWordIterationResult_memory s a h4 h5 h6 h7
    have rone : r.memory 14=1 := by rw [rmem 14 (by decide) (by decide) (by decide) (by decide)]; simp [show (14:ℕ)≠base by omega,hone]
    have rzero : r.memory 21=zeroWire := by rw [rmem 21 (by decide) (by decide) (by decide) (by decide)]; simp [show (21:ℕ)≠base by omega,hz]
    have rram (i : Fin xs.length) : r.memory (base+1+i.val+1)=xs[i.val] := by
      rw [rmem _ (by omega) (by omega) (by omega) (by omega)]
      rw [ite_eq_right (by omega)]
      have h := hram i.succ
      simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm] using h
    obtain ⟨t,ht,post,hcost⟩ := ih r (base+1) rfl hh rcount rptr rone rzero (by omega)
      (by omega) (fun x hx => hvalues x (by simp [hx])) rram
    refine ⟨t,?_,?_,?_⟩
    · rw [show 7*(v::xs).length+2=7+(7*xs.length+2) by simp; omega,machineSteps_add,hr,Option.bind_some]
      exact ht
    · refine ⟨post.pc_eq,post.halted_eq,post.count_eq,?_,post.input_eq,post.answer_eq,
        post.output_eq,post.query_eq,post.history_eq,?_⟩
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using post.pointer_eq
      · intro a h4 h5 h6 h7
        rw [post.memory_eq a h4 h5 h6 h7]
        change storeWordsMemory r.memory (base+1) (xs++[zeroWire]) a =
          storeWordsMemory (fun j => if j=base then v else s.memory j) (base+1) (xs++[zeroWire]) a
        exact storeWordsMemory_congr_at _ _ _ _ a (rmem a h4 h5 h6 h7)
    · have hciter := shiftWordIterationCost_le s cap (by simp only [hc]; omega)
        (by omega) (by rw [hptr,hv]; exact hvalues v (by simp))
      change t.elapsed ≤ s.elapsed+200*((v::xs).length+1)*wordLength cap
      change t.elapsed ≤ s.elapsed+shiftWordIterationCost s+200*(xs.length+1)*wordLength cap at hcost
      simp only [List.length_cons]
      nlinarith only [hciter,hcost]

def shiftWordScratch : List ℕ := [4,5,6,7,8,9,10,11,12,14,21]

theorem not_mem_shiftWordScratch (a : ℕ) (ha : 32 ≤ a) : a∉shiftWordScratch := by
  simp only [shiftWordScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

/-- Both executable setup and the real false-gate append precede any table update. -/
theorem machineSteps_shiftWord_gate (tail : Program) (o : Oracle) (s : MachineState) (cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hB : s.memory 20 ≤ cap) (hT : s.memory 23 ≤ cap)
    (hG : 32 ≤ s.memory 12) (hend : s.memory 12+3 ≤ cap) (hn : s.memory 8+1 ≤ cap) :
    ∃ t, machineSteps (shiftWordPrefix++tail) o 14 s=some t ∧
      t.pc=14 ∧ t.halted=false ∧ t.memory 4=s.memory 20 ∧ t.memory 5=s.memory 23 ∧
      t.memory 14=1 ∧ t.memory 21=s.memory 8 ∧ t.memory 8=s.memory 8+1 ∧
      t.memory 12=s.memory 12+3 ∧
      t.input=s.input ∧ t.answer=s.answer ∧ t.outputRev=s.outputRev ∧
      t.queryRev=s.queryRev ∧ t.queriesRev=s.queriesRev ∧
      (∀ a, a∉shiftWordScratch → t.memory a=storeWordsMemory s.memory (s.memory 12) [0,0,0] a) ∧
      t.elapsed ≤ s.elapsed+300*wordLength cap := by
  let init := shiftWordInitResult s
  let localFrame := {init with pc:=0}
  let body := appendGateResult localFrame (s.memory 8) (s.memory 12) ⟨0,0,0⟩
  have hinit := machineSteps_shiftWord_init tail o s hp hh
  have hlocal := machineSteps_appendGate_from_state [] o localFrame rfl hh rfl
    (show 32 ≤ localFrame.memory 12 from hG)
  change machineSteps appendGatePrefix o 7 localFrame=some body at hlocal
  obtain ⟨elapsed,hrun,hcost⟩ := machineSteps_relocate shiftWordInit appendGatePrefix
    (shiftWordBody++tail) 7 rfl o 7 localFrame body hlocal init.elapsed
  have he : localFrame.relocate 7 init.elapsed=init := rfl
  rw [he] at hrun
  have hrun' : machineSteps (shiftWordPrefix++tail) o 7 init=some (body.relocate 7 elapsed) := by
    simpa only [shiftWordPrefix,List.append_assoc] using hrun
  rcases appendGateResult_frame localFrame (s.memory 8) (s.memory 12) hG ⟨0,0,0⟩ with
    ⟨hpc,hhalt,h8,h12,h14,_,_,_,_,_,htime⟩
  have hlow (a : ℕ) (ha : a<32) (h8 : a≠8) (h9 : a≠9) (h10 : a≠10)
      (h11 : a≠11) (h12 : a≠12) (h14 : a≠14) : body.memory a=localFrame.memory a := by
    rw [appendGateResult_memory _ _ _ _ a h8 h9 h10 h11 h12 h14,
      storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  refine ⟨body.relocate 7 elapsed,?_,?_,hhalt,?_,?_,h14,?_,h8,h12,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change machineSteps (shiftWordPrefix++tail) o (7+7) s=_
    rw [machineSteps_add,hinit,Option.bind_some]
    exact hrun'
  · change 7+body.pc=14
    change body.pc=7 at hpc
    omega
  · exact hlow 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hlow 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hlow 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro a ha
    simp only [shiftWordScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
    rcases ha with ⟨h4,h5,h6,h7,h8,h9,h10,h11,h12,h14,h21⟩
    change body.memory a=_
    rw [appendGateResult_memory _ _ _ _ a h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [localFrame,init,shiftWordInitResult,MachineState.write,h4,h5,h9,h10,h11,h14,h21]
  · have h1 := wordLength_mono hB
    have h2 := wordLength_mono hT
    have h3 := wordLength_mono (show s.memory 8 ≤ cap by omega)
    have h4 := wordLength_pos cap
    have hb := appendGateCost_le (s.memory 8) (s.memory 12) ⟨0,0,0⟩ cap
      (by omega) (by omega) (by simp) (by simp) (by simp)
    change elapsed+init.elapsed ≤ init.elapsed+body.elapsed+7*(3*wordLength 7) at hcost
    change body.elapsed=init.elapsed+appendGateCost (s.memory 8) (s.memory 12) ⟨0,0,0⟩ at htime
    rw [show wordLength 7=3 from rfl] at hcost
    change elapsed ≤ _
    dsimp only [init,shiftWordInitResult,shiftWordInitCost] at hcost htime
    omega

/-- Exact table result, including the empty-table branch. -/
def shiftWordValues (zeroWire : ℕ) : List ℕ → List ℕ
  | [] => []
  | _::xs => xs++[zeroWire]

def shiftWordSteps (B : ℕ) : ℕ := if B=0 then 15 else 18+7*(B-1)

structure ShiftWordPost (before after : MachineState) (values : List ℕ) : Prop where
  pc_eq : after.pc=24
  halted_eq : after.halted=false
  count_eq : after.memory 4=0
  table_pointer_eq : after.memory 5=before.memory 23+(values.length-1)
  wire_eq : after.memory 8=before.memory 8+1
  zero_eq : after.memory 21=before.memory 8
  gate_pointer_eq : after.memory 12=before.memory 12+3
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a∉shiftWordScratch → after.memory a=
    storeWordsMemory (storeWordsMemory before.memory (before.memory 12) [0,0,0])
      (before.memory 23) (shiftWordValues (before.memory 8) values) a

/-- Real false gate plus an overlapping in-place forward shift; no disjoint-copy hypothesis. -/
theorem machineSteps_shiftWord (tail : Program) (o : Oracle) (s : MachineState)
    (values : List ℕ) (cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (hB : s.memory 20=values.length) (hT : 32 ≤ s.memory 23)
    (hTG : s.memory 23+values.length ≤ s.memory 12)
    (hGC : s.memory 12+3 ≤ cap) (hn : s.memory 8+1 ≤ cap)
    (hvalues : ∀ v∈values, v ≤ cap)
    (hram : ∀ i : Fin values.length, s.memory (s.memory 23+i.val)=values[i.val]) :
    ∃ t, machineSteps (shiftWordPrefix++tail) o (shiftWordSteps values.length) s=some t ∧
      ShiftWordPost s t values ∧
      t.elapsed ≤ s.elapsed+1000*(values.length+1)*wordLength cap := by
  have hG : 32 ≤ s.memory 12 := by omega
  have hBcap : s.memory 20 ≤ cap := by omega
  obtain ⟨g,hgrun,gpc,gh,g4,g5,g14,g21,g8,g12,gi,ga,go,gq,ghist,gmem,gcost⟩ :=
    machineSteps_shiftWord_gate tail o s cap hp hh hBcap (by omega) hG hGC hn
  cases values with
  | nil =>
    have gz : g.memory 4=0 := g4.trans hB
    let t := {g with pc:=24,elapsed:=g.elapsed+19}
    have ht := machineSteps_shiftWord_empty tail o g gpc gh gz
    refine ⟨t,?_,?_,?_⟩
    · change machineSteps (shiftWordPrefix++tail) o (14+1) s=_
      rw [machineSteps_add,hgrun,Option.bind_some]
      exact ht
    · refine ⟨rfl,gh,gz,?_,g8,g21,g12,gi,ga,go,gq,ghist,?_⟩
      · simpa using g5
      · intro a ha
        exact gmem a ha
    · have hw := wordLength_pos cap
      change g.elapsed+19 ≤ _
      simp only [List.length_nil]
      omega
  | cons v xs =>
    let prepared := shiftWordPrepareResult g
    have hpRun := machineSteps_shiftWord_prepare tail o g gpc gh
      (by rw [g4,hB]; simp) g14
    have pcount : prepared.memory 4=xs.length := by
      simp [prepared,shiftWordPrepareResult,MachineState.write,g4,hB]
    have pptr : prepared.memory 5=s.memory 23 := by
      simpa [prepared,shiftWordPrepareResult,MachineState.write] using g5
    have pone : prepared.memory 14=1 := by
      simpa [prepared,shiftWordPrepareResult,MachineState.write] using g14
    have pzero : prepared.memory 21=s.memory 8 := by
      simpa [prepared,shiftWordPrepareResult,MachineState.write] using g21
    have pram (i : Fin xs.length) : prepared.memory (s.memory 23+i.val+1)=xs[i.val] := by
      change (g.write 4 (g.memory 4-1)).memory _=_
      rw [show (g.write 4 (g.memory 4-1)).memory (s.memory 23+i.val+1)=
        g.memory (s.memory 23+i.val+1) by simp [MachineState.write,show s.memory 23+i.val+1≠4 by omega]]
      rw [gmem _ (not_mem_shiftWordScratch _ (by omega)),
        storeWordsMemory_outside _ _ _ _ (Or.inl (by simp only [List.length_cons] at hTG; omega))]
      simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc] using hram i.succ
    obtain ⟨t,htrun,post,tcost⟩ := machineSteps_shiftWord_loop tail o prepared
      (s.memory 23) (s.memory 8) cap xs rfl gh pcount pptr pone pzero hT
      (by simp only [List.length_cons] at hTG; omega) (by omega)
      (fun x hx => hvalues x (by simp [hx])) pram
    have low (a : ℕ) (ha : a<32) (h4 : a≠4) (h5 : a≠5) (h6 : a≠6) (h7 : a≠7) :
        t.memory a=g.memory a := by
      rw [post.memory_eq a h4 h5 h6 h7,storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
      simp [prepared,shiftWordPrepareResult,MachineState.write,h4]
    refine ⟨t,?_,?_,?_⟩
    · rw [show shiftWordSteps (v::xs).length=14+(2+(7*xs.length+2)) by simp [shiftWordSteps]; omega]
      rw [machineSteps_add,hgrun,Option.bind_some,machineSteps_add,hpRun,Option.bind_some]
      exact htrun
    · refine ⟨post.pc_eq,post.halted_eq,post.count_eq,?_,?_,?_,?_,
        post.input_eq.trans gi,post.answer_eq.trans ga,post.output_eq.trans go,
        post.query_eq.trans gq,post.history_eq.trans ghist,?_⟩
      · simpa only [List.length_cons,Nat.add_sub_cancel] using post.pointer_eq
      · rw [low 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact g8
      · rw [low 21 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact g21
      · rw [low 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact g12
      · intro a ha
        have ha' := ha
        simp only [shiftWordScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha'
        rw [post.memory_eq a ha'.1 ha'.2.1 ha'.2.2.1 ha'.2.2.2.1]
        apply storeWordsMemory_congr_at
        change (g.write 4 (g.memory 4-1)).memory a=_
        simp only [MachineState.write,ha'.1,↓reduceIte]
        exact gmem a ha
    · have hbW := wordLength_mono hBcap
      have hw := wordLength_pos cap
      change t.elapsed ≤ g.elapsed+40+2*wordLength (g.memory 4)+200*(xs.length+1)*wordLength cap at tcost
      rw [g4] at tcost
      simp only [List.length_cons]
      nlinarith only [tcost,gcost,hbW,hw]

theorem shiftWordValues_length (zeroWire : ℕ) (xs : List ℕ) :
    (shiftWordValues zeroWire xs).length=xs.length := by
  cases xs <;> simp [shiftWordValues]

theorem shiftWordValues_get (zeroWire : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    (shiftWordValues zeroWire xs)[i.val]'(by rw [shiftWordValues_length]; exact i.isLt) =
      if h : i.val+1<xs.length then xs[i.val+1] else zeroWire := by
  cases xs with
  | nil => exact Fin.elim0 i
  | cons v xs =>
    change (xs++[zeroWire])[i.val] = _
    by_cases h : i.val<xs.length
    · rw [List.getElem_append_left h]
      simp only [List.length_cons,show i.val+1<xs.length+1 by omega,dite_true,List.getElem_cons_succ]
    · have hi : i.val=xs.length := by have := i.isLt; simp only [List.length_cons] at this; omega
      simp [hi]

/-- Every changed table cell has the literal shift value, including the saved false LSB. -/
theorem ShiftWordPost.table {s t : MachineState} {values : List ℕ}
    (h : ShiftWordPost s t values) (hT : 32 ≤ s.memory 23) (i : Fin values.length) :
    t.memory (s.memory 23+i.val)=
      if hv : i.val+1<values.length then values[i.val+1] else s.memory 8 := by
  rw [h.memory_eq _ (not_mem_shiftWordScratch _ (by omega))]
  have hg := storeWordsMemory_get (storeWordsMemory s.memory (s.memory 12) [0,0,0])
    (s.memory 23) (shiftWordValues (s.memory 8) values)
    ⟨i.val,by rw [shiftWordValues_length]; exact i.isLt⟩
  exact hg.trans (shiftWordValues_get (s.memory 8) values i)

theorem ShiftWordPost.gate {s t : MachineState} {values : List ℕ}
    (h : ShiftWordPost s t values) (hG : 32 ≤ s.memory 12)
    (hTG : s.memory 23+values.length ≤ s.memory 12) (i : Fin 3) :
    t.memory (s.memory 12+i.val)=0 := by
  rw [h.memory_eq _ (not_mem_shiftWordScratch _ (by omega)),
    storeWordsMemory_outside _ _ _ _ (Or.inr (by rw [shiftWordValues_length]; omega))]
  have hg := storeWordsMemory_get s.memory (s.memory 12) [0,0,0] i
  fin_cases i <;> exact hg

theorem ShiftWordPost.outside {s t : MachineState} {values : List ℕ}
    (h : ShiftWordPost s t values) (a : ℕ) (ha : a∉shiftWordScratch)
    (ht : a<s.memory 23 ∨ s.memory 23+values.length ≤ a)
    (hg : a<s.memory 12 ∨ s.memory 12+3 ≤ a) : t.memory a=s.memory a := by
  rw [h.memory_eq a ha,storeWordsMemory_outside _ _ _ _ (by simpa only [shiftWordValues_length] using ht),
    storeWordsMemory_outside _ _ _ _ (by simpa using hg)]

/-- Low metadata outside the literal scratch set is preserved, including19,20,23,24,30,31. -/
theorem ShiftWordPost.control {s t : MachineState} {values : List ℕ}
    (h : ShiftWordPost s t values) (hT : 32 ≤ s.memory 23) (hG : 32 ≤ s.memory 12)
    (a : ℕ) (ha : a<32) (hs : a∉shiftWordScratch) : t.memory a=s.memory a :=
  h.outside a hs (Or.inl (by omega)) (Or.inl (by omega))

/-- Finite-table interface for subsequent actual multiplier stages. -/
theorem machineSteps_shiftWord_table (tail : Program) (o : Oracle) (s : MachineState)
    (B T n G cap : ℕ) (refs : Fin B → ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hB : s.memory 20=B) (hT : s.memory 23=T)
    (hn : s.memory 8=n) (hG : s.memory 12=G)
    (hbase : 32 ≤ T) (hTG : T+B ≤ G) (hGC : G+3 ≤ cap) (hnC : n+1 ≤ cap)
    (hvals : ∀ i, refs i ≤ cap) (hram : ∀ i, s.memory (T+i.val)=refs i) :
    ∃ t, machineSteps (shiftWordPrefix++tail) o (shiftWordSteps B) s=some t ∧
      t.pc=24 ∧ t.halted=false ∧ t.memory 21=n ∧ t.memory 8=n+1 ∧ t.memory 12=G+3 ∧
      (∀ i : Fin B, t.memory (T+i.val)=shiftedWireIndex n refs i) ∧
      (∀ i : Fin 3, t.memory (G+i.val)=0) ∧
      t.input=s.input ∧ t.answer=s.answer ∧ t.outputRev=s.outputRev ∧
      t.queryRev=s.queryRev ∧ t.queriesRev=s.queriesRev ∧
      (∀ a, a∉shiftWordScratch → (a<T ∨ T+B ≤ a) → (a<G ∨ G+3 ≤ a) → t.memory a=s.memory a) ∧
      t.elapsed ≤ s.elapsed+1000*(B+1)*wordLength cap := by
  obtain ⟨t,hr,post,hcost⟩ := machineSteps_shiftWord tail o s (List.ofFn refs) cap hp hh
    (by simpa using hB) (by omega) (by simpa [hT,hG] using hTG) (by omega) (by omega)
    (by intro v hv; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv; exact hvals i)
    (by intro i; simpa [hT] using hram ⟨i.val,by simpa using i.isLt⟩)
  refine ⟨t,?_,post.pc_eq,post.halted_eq,?_,?_,?_,?_,?_,post.input_eq,post.answer_eq,
    post.output_eq,post.query_eq,post.history_eq,?_,?_⟩
  · simpa only [List.length_ofFn] using hr
  · exact post.zero_eq.trans hn
  · simpa only [hn] using post.wire_eq
  · simpa only [hG] using post.gate_pointer_eq
  · intro i
    have h := post.table (by omega) ⟨i.val,by simp⟩
    simpa only [hT,hn,List.length_ofFn,List.getElem_ofFn,shiftedWireIndex] using h
  · intro i
    simpa only [hG] using post.gate (by omega) (by simpa [hT,hG] using hTG) i
  · intro a ha ht hg
    exact post.outside a ha (by simpa [hT] using ht) (by simpa [hG] using hg)
  · simpa only [List.length_ofFn] using hcost

/-- The stored shifted word and saved false carry are the actual source doubleWithZero outputs. -/
theorem machineSteps_shiftWord_doubleWithZero (tail : Program) (o : Oracle)
    {m n B : ℕ} (base : GateChain m n) (c : BooleanCircuit B B) (wiring : Fin B → Fin n)
    (s : MachineState) (T G cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (hB : s.memory 20=B) (hT : s.memory 23=T) (hn : s.memory 8=n+c.gateCount)
    (hG : s.memory 12=G) (hbase : 32 ≤ T) (hTG : T+B ≤ G)
    (hGC : G+3 ≤ cap) (hnC : n+c.gateCount+1 ≤ cap)
    (hram : ∀ i, s.memory (T+i.val)=((base.splice c.chain wiring).2 (c.outputs i)).val) :
    ∃ t, machineSteps (shiftWordPrefix++tail) o (shiftWordSteps B) s=some t ∧
      t.pc=24 ∧ t.halted=false ∧
      t.memory 21=((base.splice (BooleanCircuit.doubleWithZero c).chain wiring).2
        ((BooleanCircuit.doubleWithZero c).outputs (Fin.last B))).val ∧
      t.memory 8=n+c.gateCount+1 ∧ t.memory 12=G+3 ∧
      (∀ i : Fin B, t.memory (T+i.val)=
        ((base.splice (BooleanCircuit.doubleWithZero c).chain wiring).2
          ((BooleanCircuit.doubleWithZero c).outputs i.castSucc)).val) ∧
      (∀ i : Fin 3, t.memory (G+i.val)=0) ∧
      t.input=s.input ∧ t.answer=s.answer ∧ t.outputRev=s.outputRev ∧
      t.queryRev=s.queryRev ∧ t.queriesRev=s.queriesRev ∧
      (∀ a, a∉shiftWordScratch → (a<T ∨ T+B ≤ a) → (a<G ∨ G+3 ≤ a) → t.memory a=s.memory a) ∧
      t.elapsed ≤ s.elapsed+1000*(B+1)*wordLength cap := by
  let refs := fun i => ((base.splice c.chain wiring).2 (c.outputs i)).val
  have hc (i : Fin B) : refs i ≤ cap := by
    have hi := ((base.splice c.chain wiring).2 (c.outputs i)).isLt
    change refs i<n+c.gateCount at hi
    omega
  obtain ⟨t,hr,hpc,hh',h21,h8,h12,hout,hgate,hi,ha,ho,hq,hhist,hframe,hcost⟩ :=
    machineSteps_shiftWord_table tail o s B T (n+c.gateCount) G cap refs hp hh hB hT hn hG
      hbase hTG hGC hnC hc hram
  refine ⟨t,hr,hpc,hh',?_,h8,h12,?_,hgate,hi,ha,ho,hq,hhist,hframe,hcost⟩
  · rw [base.splice_doubleWithZero_carry c wiring]
    exact h21
  · intro i
    rw [base.splice_doubleWithZero_output c wiring i]
    exact hout i

end Autoformalization.ReLUQuadrature
