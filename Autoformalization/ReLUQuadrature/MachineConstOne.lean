module

public import Autoformalization.ReLUQuadrature.MachineConstOneSteps

/-! Actual shared-constant and output-table generation for the exact source word one. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def constOneGateScratch : List ℕ := [6,8,9,10,11,12,14,16,17,18]

private theorem constOne_append_low (s : MachineState) (wire base : ℕ) (record : GateRecord)
    (i : ℕ) (hi : i < base) (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10)
    (h11 : i ≠ 11) (h12 : i ≠ 12) (h14 : i ≠ 14) :
    (appendGateResult s wire base record).memory i = s.memory i := by
  rw [appendGateResult_memory s wire base record i h8 h9 h10 h11 h12 h14,
    storeWordsMemory_outside _ _ _ _ (Or.inl hi)]

/-- All two fixed gates and their saved real references are created in twenty-three instructions. -/
theorem machineSteps_constOne_gates (tail : Program) (oracle : Oracle) (s : MachineState) (cap : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hB : s.memory 4 ≤ cap)
    (hG : 32 ≤ s.memory 12) (hGC : s.memory 12+6 ≤ cap) (hn : s.memory 8+2 ≤ cap) :
    ∃ result, machineSteps (constOneMachinePrefix++tail) oracle 23 s = some result ∧
      result.pc=23 ∧ result.halted=false ∧ result.memory 6=s.memory 8 ∧
      result.memory 8=s.memory 8+2 ∧ result.memory 12=s.memory 12+6 ∧
      result.memory 16=s.memory 4 ∧ result.memory 17=s.memory 8 ∧ result.memory 18=s.memory 8+1 ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      (∀ i, i ∉ constOneGateScratch → result.memory i = storeWordsMemory s.memory (s.memory 12) [0,0,0,0,1,0] i) ∧
      result.elapsed ≤ s.elapsed+700*wordLength cap := by
  let init := constOneInitResult s
  let f0 := {init with pc := 0}
  let bodyF := appendGateResult f0 (s.memory 8) (s.memory 12) ⟨0,0,0⟩
  have hiRun : machineSteps (constOneMachinePrefix++tail) oracle 7 s=some init := by
    simpa only [constOneMachinePrefix, List.append_assoc] using machineSteps_constOne_init
      (relocateProgram 7 appendGatePrefix++constOneTrueInstructions++relocateProgram 16 appendGatePrefix++
        relocateProgram 23 fillPrefix++relocateProgram 29 constOneFinishInstructions++tail) oracle s hpc hh
  have hfLocal := machineSteps_appendGate_from_state [] oracle f0 rfl hh rfl
    (show 32 ≤ f0.memory 12 from hG)
  change machineSteps appendGatePrefix oracle 7 f0=some bodyF at hfLocal
  obtain ⟨fTime, hfRun, hfCost⟩ := constOne_embed tail oracle constOneInitInstructions appendGatePrefix
    (constOneTrueInstructions++relocateProgram 16 appendGatePrefix++relocateProgram 23 fillPrefix++
      relocateProgram 29 constOneFinishInstructions++tail) 7 7 rfl (by rfl) init bodyF rfl hfLocal
  let fs := bodyF.relocate 7 fTime
  rcases appendGateResult_frame f0 (s.memory 8) (s.memory 12) hG ⟨0,0,0⟩ with
    ⟨fpc,fh,f8,f12,f14,_,_,_,_,_,ft⟩
  have fsPC : fs.pc=14 := by change 7+bodyF.pc=14; change bodyF.pc=7 at fpc; omega
  have fsMem (i : ℕ) (hi : i ∉ constOneGateScratch) :
      fs.memory i=storeWordsMemory s.memory (s.memory 12) [0,0,0] i := by
    simp only [constOneGateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    rcases hi with ⟨h6,h8,h9,h10,h11,h12,h14,h16,h17,h18⟩
    change (appendGateResult f0 (s.memory 8) (s.memory 12) ⟨0,0,0⟩).memory i = _
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [f0,init,constOneInitResult,MachineState.write,h6,h9,h10,h11,h14,h16,h17]
  have f6 : fs.memory 6=s.memory 8 := constOne_append_low f0 _ _ _ 6 (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have f16 : fs.memory 16=s.memory 4 := constOne_append_low f0 _ _ _ 16 (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have f17 : fs.memory 17=s.memory 8 := constOne_append_low f0 _ _ _ 17 (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have f9 : fs.memory 9=0 := by simp [fs,bodyF,appendGateResult,appendGateInput,MachineState.relocate,MachineState.write,
    show (9:ℕ) ≠ s.memory 12 by omega,show (9:ℕ) ≠ s.memory 12+1 by omega,show (9:ℕ) ≠ s.memory 12+2 by omega]
  have f11 : fs.memory 11=0 := by simp [fs,bodyF,appendGateResult,appendGateInput,MachineState.relocate,MachineState.write,
    show (11:ℕ) ≠ s.memory 12 by omega,show (11:ℕ) ≠ s.memory 12+1 by omega,show (11:ℕ) ≠ s.memory 12+2 by omega]
  have htLocal := machineSteps_constOne_true [] oracle {fs with pc := 0} rfl fh
  simp only [List.append_nil] at htLocal
  let preT := constOneInitInstructions++relocateProgram 7 appendGatePrefix
  obtain ⟨tTime, htRun, htCost⟩ := constOne_embed tail oracle preT constOneTrueInstructions
    (relocateProgram 16 appendGatePrefix++relocateProgram 23 fillPrefix++relocateProgram 29 constOneFinishInstructions++tail)
    14 2 (by decide) (by rfl) fs _ fsPC htLocal
  let ts := (constOneTrueResult {fs with pc := 0}).relocate 14 tTime
  let tf := {ts with pc := 0}
  let bodyT := appendGateResult tf (s.memory 8+1) (s.memory 12+3) ⟨0,1,0⟩
  have t8 : tf.memory 8=s.memory 8+1 := f8
  have t12 : tf.memory 12=s.memory 12+3 := f12
  have t14 : tf.memory 14=1 := f14
  have t9 : tf.memory 9=0 := f9
  have t11 : tf.memory 11=0 := f11
  have hbLocal := machineSteps_appendGate_from_state [] oracle tf rfl fh t14 (by rw [t12]; omega)
  simp only [List.append_nil,t8,t12,t9,t11] at hbLocal
  change machineSteps appendGatePrefix oracle 7 tf=some bodyT at hbLocal
  let preB := preT++constOneTrueInstructions
  obtain ⟨elapsed, hbRun, hbCost⟩ := constOne_embed tail oracle preB appendGatePrefix
    (relocateProgram 23 fillPrefix++relocateProgram 29 constOneFinishInstructions++tail)
    16 7 (by decide) (by rfl) ts bodyT rfl hbLocal
  rcases appendGateResult_frame tf (s.memory 8+1) (s.memory 12+3) (by omega) ⟨0,1,0⟩ with
    ⟨bpc,bh,b8,b12,_,_,_,_,_,_,bt⟩
  have bl (i : ℕ) (hi : i < 32) (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10)
      (h11 : i ≠ 11) (h12 : i ≠ 12) (h14 : i ≠ 14) : bodyT.memory i=tf.memory i :=
    constOne_append_low tf _ _ _ i (by omega) h8 h9 h10 h11 h12 h14
  refine ⟨bodyT.relocate 16 elapsed, ?_, ?_, bh, ?_, b8, b12, ?_, ?_, ?_, rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change machineSteps (constOneMachinePrefix++tail) oracle (7+(7+(2+7))) s = _
    rw [machineSteps_add,hiRun,Option.bind_some,machineSteps_add,hfRun,Option.bind_some,
      machineSteps_add,htRun,Option.bind_some]
    exact hbRun
  · change 16+bodyT.pc=23
    change bodyT.pc=7 at bpc
    omega
  · change bodyT.memory 6=_
    rw [bl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact f6
  · change bodyT.memory 16=_
    rw [bl 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact f16
  · change bodyT.memory 17=_
    rw [bl 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact f17
  · change bodyT.memory 18=_
    rw [bl 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact f8
  · intro i hi
    have hfmem := fsMem i hi
    simp only [constOneGateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    rcases hi with ⟨h6,h8,h9,h10,h11,h12,h14,h16,h17,h18⟩
    change (appendGateResult tf (s.memory 8+1) (s.memory 12+3) ⟨0,1,0⟩).memory i = _
    rw [appendGateResult_memory _ _ _ _ i h8 h9 h10 h11 h12 h14]
    change storeWordsMemory tf.memory (s.memory 12+3) [0,1,0] i =
      storeWordsMemory s.memory (s.memory 12) ([0,0,0]++[0,1,0]) i
    rw [storeWordsMemory_append]
    apply storeWordsMemory_congr_at
    simpa [tf,ts,constOneTrueResult,MachineState.relocate,MachineState.write,h10,h18] using hfmem
  · have hfc := appendGateCost_le (s.memory 8) (s.memory 12) (⟨0,0,0⟩ : GateRecord) cap
      (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have htc := appendGateCost_le (s.memory 8+1) (s.memory 12+3) (⟨0,1,0⟩ : GateRecord) cap
      (by omega) (by omega) (Nat.zero_le _) (by change 1 ≤ cap; omega) (Nat.zero_le _)
    have hw := wordLength_pos cap
    have hB' := wordLength_mono hB
    have hn' := wordLength_mono (show s.memory 8 ≤ cap by omega)
    have hn1 := wordLength_mono (show s.memory 8+1 ≤ cap by omega)
    change bodyF.elapsed=f0.elapsed+appendGateCost (s.memory 8) (s.memory 12) ⟨0,0,0⟩ at ft
    change bodyT.elapsed=tf.elapsed+appendGateCost (s.memory 8+1) (s.memory 12+3) ⟨0,1,0⟩ at bt
    change fTime ≤ bodyF.elapsed+7*(3*wordLength 7) at hfCost
    change tTime ≤ fTime+23+wordLength (fs.memory 8)+2*(3*wordLength 14) at htCost
    change elapsed ≤ bodyT.elapsed+7*(3*wordLength 16) at hbCost
    have fs8 : fs.memory 8=s.memory 8+1 := f8
    rw [fs8] at htCost
    have fi : f0.elapsed=s.elapsed+90+wordLength (s.memory 4)+2*wordLength (s.memory 8) := rfl
    have ti : tf.elapsed=tTime := rfl
    change elapsed ≤ _
    rw [show wordLength 7=3 from rfl] at hfCost
    rw [show wordLength 14=4 from rfl] at htCost
    rw [show wordLength 16=5 from rfl] at hbCost
    omega

def constOneScratch : List ℕ := 4::5::7::constOneGateScratch

/-- The actual two-gate generator fills the table and patches only the positive-width last bit. -/
theorem machineSteps_constOne (tail : Program) (oracle : Oracle) (s : MachineState)
    (B O G n cap : ℕ) (hpc : s.pc=0) (hh : s.halted=false)
    (h4 : s.memory 4=B) (h5 : s.memory 5=O) (h8 : s.memory 8=n) (h12 : s.memory 12=G)
    (hO : 32 ≤ O) (hG : 32 ≤ G) (hdisjoint : O+B ≤ G ∨ G+6 ≤ O)
    (hOC : O+B ≤ cap) (hGC : G+6 ≤ cap) (hn : n+2 ≤ cap) :
    ∃ r, machineSteps (constOneMachinePrefix++tail) oracle (5*B+25+(if B=0 then 1 else 4)) s=some r ∧
      r.pc=33 ∧ r.halted=false ∧ r.memory 8=n+2 ∧ r.memory 12=G+6 ∧ r.memory 5=O+B ∧
      (∀ i : Fin 6, r.memory (G+i.val)=([0,0,0,0,1,0] : List ℕ)[i.val]) ∧
      (∀ i : Fin B, r.memory (O+i.val)=n+(signedBits B 1 i).toNat) ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      (∀ a, a ∉ constOneScratch → (a<O ∨ O+B≤a) → (a<G ∨ G+6≤a) → r.memory a=s.memory a) ∧
      r.elapsed ≤ s.elapsed+2000*(B+1)*wordLength cap := by
  obtain ⟨gates,hgRun,hgpc,hgh,hg6,hg8,hg12,hg16,hg17,hg18,hgi,hga,hgo,hgq,hghist,hgmem,hgCost⟩ :=
    machineSteps_constOne_gates tail oracle s cap hpc hh (by rw [h4]; omega)
      (by rw [h12]; exact hG) (by rw [h12]; exact hGC) (by rw [h8]; exact hn)
  have gm (a : ℕ) (ha : a ∉ constOneGateScratch) (hout : a<G ∨ G+6≤a) : gates.memory a=s.memory a := by
    rw [hgmem a ha,h12,storeWordsMemory_outside _ _ _ _ (by simpa using hout)]
  have g4 : gates.memory 4=B := (gm 4 (by decide) (Or.inl (by omega))).trans h4
  have g5 : gates.memory 5=O := (gm 5 (by decide) (Or.inl (by omega))).trans h5
  have g6 : gates.memory 6=n := hg6.trans h8
  let fframe := {gates with pc := 0}
  obtain ⟨fr,hfr,hfpc,hfh,hf4,hf5,hf6,hf7,hfi,hfa,hfo,hfq,hfhist,hfcells,hfmem,hfoutside,hfCost⟩ :=
    machineSteps_fill_spec [] oracle fframe B O n cap hO hOC (by omega)
  have fentry := fillEntry_eq_self fframe rfl hgh
  change fillEntry fframe (gates.memory 4) (gates.memory 5) (gates.memory 6)=fframe at fentry
  rw [g4,g5,g6] at fentry
  simp only [List.append_nil,fentry] at hfr
  let preF := constOneInitInstructions++relocateProgram 7 appendGatePrefix++constOneTrueInstructions++
    relocateProgram 16 appendGatePrefix
  obtain ⟨fTime,hfRun,hfReloc⟩ := constOne_embed tail oracle preF fillPrefix
    (relocateProgram 29 constOneFinishInstructions++tail) 23 (5*B+2) (by decide) (by rfl)
    gates fr hgpc hfr
  let fs := fr.relocate 23 fTime
  have flow (a : ℕ) (ha : a<4 ∨ 7<a) (hlo : a<32) : fs.memory a=gates.memory a :=
    hfoutside a ha (Or.inl (by omega))
  have f16 : fs.memory 16=B := (flow 16 (by decide) (by decide)).trans (hg16.trans h4)
  have f18 : fs.memory 18=n+1 := (flow 18 (by decide) (by decide)).trans (hg18.trans (congrArg (·+1) h8))
  obtain ⟨finish,heRun,hepc,heh,hemem,hei,hea,heo,heq,hehist,heCost⟩ :=
    machineSteps_constOne_finish [] oracle {fs with pc := 0} B O n cap rfl hfh
      f16 hf5 f18 hf7 hO hOC (by omega)
  simp only [List.append_nil] at heRun
  let preE := preF++relocateProgram 23 fillPrefix
  have fpc : fs.pc=29 := by change 23+fr.pc=29; rw [hfpc]
  obtain ⟨elapsed,heGlobal,heReloc⟩ := constOne_embed tail oracle preE constOneFinishInstructions tail
    29 (if B=0 then 1 else 4) (by decide) (by rfl) fs finish fpc heRun
  have elow (a : ℕ) (ha : a<32) : finish.memory a=fs.memory a := by
    rw [hemem]
    have hpatch : ¬(B≠0 ∧ a=O+B-1) := by omega
    simp only [hpatch,↓reduceIte]
  refine ⟨finish.relocate 29 elapsed, ?_, ?_, heh, ?_, ?_, ?_, ?_, ?_,
    hei.trans (hfi.trans hgi), hea.trans (hfa.trans hga), heo.trans (hfo.trans hgo),
    heq.trans (hfq.trans hgq), hehist.trans (hfhist.trans hghist), ?_, ?_⟩
  · have hfuel : 5*B+25+(if B=0 then 1 else 4)=23+((5*B+2)+(if B=0 then 1 else 4)) := by omega
    rw [hfuel,machineSteps_add,hgRun,Option.bind_some,machineSteps_add,hfRun,Option.bind_some]
    exact heGlobal
  · change 29+finish.pc=33
    rw [hepc]
  · change finish.memory 8=n+2
    rw [elow 8 (by decide),flow 8 (by decide) (by decide),hg8,h8]
  · change finish.memory 12=G+6
    rw [elow 12 (by decide),flow 12 (by decide) (by decide),hg12,h12]
  · change finish.memory 5=O+B
    rw [elow 5 (by decide)]
    exact hf5
  · intro i
    have hi := i.isLt
    change finish.memory (G+i.val)=_
    rw [hemem]
    have hpatch : ¬(B≠0 ∧ G+i.val=O+B-1) := by omega
    simp only [hpatch,↓reduceIte]
    change fr.memory (G+i.val)=_
    rw [hfoutside (G+i.val) (Or.inr (by omega)) (by omega)]
    change gates.memory (G+i.val)=_
    rw [hgmem _ (by simp only [constOneGateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]; omega),h12]
    exact storeWordsMemory_get s.memory G [0,0,0,0,1,0] i
  · intro i
    have hi := i.isLt
    change finish.memory (O+i.val)=_
    rw [hemem,signedBits_one]
    by_cases hlast : i.val+1=B
    · have hpatch : B≠0 ∧ O+i.val=O+B-1 := by omega
      simp [hpatch,hlast]
    · have hpatch : ¬(B≠0 ∧ O+i.val=O+B-1) := by omega
      simp only [hpatch,↓reduceIte,hlast,decide_false,Bool.toNat_false,Nat.add_zero]
      exact hfcells i
  · intro a ha hout hrec
    change finish.memory a=s.memory a
    rw [hemem]
    have hpatch : ¬(B≠0 ∧ a=O+B-1) := by omega
    simp only [hpatch,↓reduceIte]
    have hsmall : a<4 ∨ 7<a := by
      simp only [constOneScratch,constOneGateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
      omega
    have hgate : a ∉ constOneGateScratch := by
      simp only [constOneScratch,List.mem_cons,not_or] at ha
      exact ha.2.2.2
    change fr.memory a=s.memory a
    rw [hfoutside a hsmall hout]
    exact gm a hgate hrec
  · have hw := wordLength_pos cap
    have hBW := Nat.le_mul_of_pos_right B hw
    have hsteps : (if B=0 then 1 else 4) ≤ 4 := by split <;> omega
    change fr.elapsed ≤ gates.elapsed+100*(B+1)*wordLength cap at hfCost
    change fTime ≤ fr.elapsed+(5*B+2)*(3*wordLength 23) at hfReloc
    change finish.elapsed ≤ fTime+62*wordLength cap at heCost
    change elapsed ≤ finish.elapsed+(if B=0 then 1 else 4)*(3*wordLength 29) at heReloc
    rw [show wordLength 23=5 from rfl] at hfReloc
    rw [show wordLength 29=5 from rfl] at heReloc
    change elapsed ≤ _
    nlinarith only [hgCost,hfCost,hfReloc,heCost,heReloc,hw,hBW,hsteps]

/-- Exact actual records and output references of the existing typed literal-one source circuit. -/
theorem machineSteps_constOne_splice (tail : Program) (oracle : Oracle) {m n : ℕ}
    (base : GateChain m n) (B O G cap : ℕ) (wiring : Fin B → Fin n) (s : MachineState)
    (hpc : s.pc=0) (hh : s.halted=false)
    (h4 : s.memory 4=B) (h5 : s.memory 5=O) (h8 : s.memory 8=n) (h12 : s.memory 12=G)
    (hO : 32 ≤ O) (hG : 32 ≤ G) (hdisjoint : O+B ≤ G ∨ G+6 ≤ O)
    (hOC : O+B ≤ cap) (hGC : G+6 ≤ cap) (hn : n+2 ≤ cap) :
    ∃ r, machineSteps (constOneMachinePrefix++tail) oracle (5*B+25+(if B=0 then 1 else 4)) s=some r ∧
      r.pc=33 ∧ r.halted=false ∧ r.memory 8=n+2 ∧ r.memory 12=G+6 ∧ r.memory 5=O+B ∧
      (∀ i, i<6 → ((base.splice (BooleanCircuit.constBits B B (signedBits B 1)).chain wiring).1.ramWords)[base.ramWords.length+i]? = some (r.memory (G+i))) ∧
      (∀ i : Fin B, r.memory (O+i.val) = ((base.splice (BooleanCircuit.constBits B B (signedBits B 1)).chain wiring).2
        ((BooleanCircuit.constBits B B (signedBits B 1)).outputs i)).val) ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      (∀ a, a ∉ constOneScratch → (a<O ∨ O+B≤a) → (a<G ∨ G+6≤a) → r.memory a=s.memory a) ∧
      r.elapsed ≤ s.elapsed+2000*(B+1)*wordLength cap := by
  obtain ⟨r,hr,hpc',hh',h8',h12',h5',hrecords,houtputs,hi,ha,ho,hq,hhist,hmem,hcost⟩ :=
    machineSteps_constOne tail oracle s B O G n cap hpc hh h4 h5 h8 h12 hO hG hdisjoint hOC hGC hn
  refine ⟨r,hr,hpc',hh',h8',h12',h5',?_,?_,hi,ha,ho,hq,hhist,hmem,hcost⟩
  · intro i hi
    rw [GateChain.splice_constBits_ramWords,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (show i < ([0,0,0,0,1,0] : List ℕ).length from hi)]
    rw [hrecords ⟨i,hi⟩]
  · intro i
    rw [GateChain.splice_constBits_output]
    exact houtputs i

end Autoformalization.ReLUQuadrature
