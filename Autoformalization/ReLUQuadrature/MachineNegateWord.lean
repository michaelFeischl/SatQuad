module

public import Autoformalization.ReLUQuadrature.MachineNegateWordMemory

/-! Actual NOT, constant-one and word-adder execution for the existing source negateWord circuit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Ordered word tables and an append-only gate arena support the literal fixed negation program. -/
theorem machineSteps_negateWord (tail : Program) (o : Oracle) (s : MachineState)
    (B L T U O G n cap : ℕ) (inputs : Fin B → ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hUmem : s.memory 30=U) (hOmem : s.memory 31=O) (hnmem : s.memory 8=n) (hGmem : s.memory 12=G)
    (hL : 32 ≤ L) (hLT : L+B ≤ T) (hTU : T+B ≤ U) (hUO : U+B ≤ O) (hOG : O+B ≤ G)
    (hGC : G+51*B+9 ≤ cap) (hnC : n+17*B+3 ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=inputs i) (hvalues : ∀ i, inputs i ≤ cap) :
    ∃ result,
      machineSteps (negateMachinePrefix++tail) o (213*B+52+(if B=0 then 1 else 4)) s=some result ∧
      NegateWordPost s result B L T U O G n inputs ∧
      result.elapsed ≤ s.elapsed+60000*(B+1)*wordLength cap := by
  let initialized := negateInitResult s
  let nf := {initialized with pc:=0,elapsed:=0}
  have hnfInput (i : Fin B) : nf.memory (L+i.val)=inputs i := by
    rw [show nf.memory (L+i.val)=s.memory (L+i.val) from
      negateInitResult_memory s _ (not_mem_negateScratch _ (by omega))]
    exact hinputs i
  obtain ⟨nr,hnrun,hnpost,hncost⟩ := machineSteps_not_loop [] o B L T G n cap inputs nf rfl hh
    (by simp [nf,initialized,negateInitResult,MachineState.write,hLmem])
    (by simp [nf,initialized,negateInitResult,MachineState.write,hTmem])
    (by simp [nf,initialized,negateInitResult,MachineState.write,hBmem])
    (by simpa [nf,initialized,negateInitResult,MachineState.write] using hnmem)
    (by simpa [nf,initialized,negateInitResult,MachineState.write] using hGmem)
    hL (by omega) (by omega) (by omega) (by omega) (Or.inr hLT) (by omega) (by omega) hnfInput hvalues
  simp only [List.append_nil] at hnrun
  let nsuffix := negateOneInstructions++relocateProgram 22 constOneMachinePrefix++
    negateAddInstructions++relocateProgram 59 addWordsMachinePrefix++tail
  obtain ⟨ntime,hnGlobal,hnReloc⟩ := machineSteps_relocate negateInitInstructions notMachinePrefix nsuffix
    3 rfl o (14*B+4) nf nr hnrun initialized.elapsed
  have hnentry : nf.relocate 3 initialized.elapsed=initialized := rfl
  rw [hnentry] at hnGlobal
  let actualNot := nr.relocate 3 ntime
  have hnRun : machineSteps (negateMachinePrefix++tail) o (14*B+4) initialized=some actualNot := by
    simpa only [nsuffix,negateMachinePrefix,List.append_assoc] using hnGlobal
  have hinitRun : machineSteps (negateMachinePrefix++tail) o 3 s=some initialized := by
    simpa only [nsuffix,negateMachinePrefix,List.append_assoc] using
      machineSteps_negate_init (relocateProgram 3 notMachinePrefix++nsuffix) o s hp hh
  have nm (i : ℕ) (hi : i∉negateScratch) (hrec : i < G ∨ G+3*B ≤ i) (hout : i < T ∨ T+B ≤ i) :
      actualNot.memory i=s.memory i := by
    change nr.memory i=s.memory i
    rw [hnpost.memory_eq i (not_mem_negateScratch_not i hi) hrec hout]
    exact negateInitResult_memory s i hi
  have nmeta (i : ℕ) (hi : i∈[19,20,23,30,31]) : actualNot.memory i=s.memory i := by
    obtain ⟨hnot,hlo⟩ := negate_metadata_indices i hi
    exact nm i hnot (Or.inl (by omega)) (Or.inl (by omega))
  have hnpc : actualNot.pc=20 := by change 3+nr.pc=20; rw [hnpost.pc_eq]
  let onePrepared := negateOneResult actualNot
  let preC := negateInitInstructions++relocateProgram 3 notMachinePrefix++negateOneInstructions
  have hpreC : preC.length=22 := by simp [preC,negateInitInstructions,negateOneInstructions,notMachinePrefix_length]
  have honeRun : machineSteps (negateMachinePrefix++tail) o 2 actualNot=some onePrepared := by
    have hlen : (negateInitInstructions++relocateProgram 3 notMachinePrefix).length=20 := by
      simp [negateInitInstructions,notMachinePrefix_length]
    have h := machineSteps_negate_one_prepare (negateInitInstructions++relocateProgram 3 notMachinePrefix)
      (relocateProgram 22 constOneMachinePrefix++negateAddInstructions++relocateProgram 59 addWordsMachinePrefix++tail)
      hlen o actualNot hnpc hnpost.halted_eq
    simpa only [negateMachinePrefix,List.append_assoc] using h
  let cf := {onePrepared with pc:=0,elapsed:=0}
  obtain ⟨cr,hcrun,hcpc,hch,hc8,hc12,hc5,hcRecords,hcOutputs,hci,hca,hco,hcq,hchist,hcmem,hccost⟩ :=
    machineSteps_constOne [] o cf B U (G+3*B) (n+B) cap rfl hnpost.halted_eq
      (by simp [cf,onePrepared,negateOneResult,MachineState.write,nmeta,hBmem])
      (by simp [cf,onePrepared,negateOneResult,MachineState.write,nmeta,hUmem])
      (by simpa [cf,onePrepared,negateOneResult,MachineState.write,actualNot,MachineState.relocate] using hnpost.wire_eq)
      (by simpa [cf,onePrepared,negateOneResult,MachineState.write,actualNot,MachineState.relocate] using hnpost.pointer_eq)
      (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega) (by omega)
  simp only [List.append_nil] at hcrun
  obtain ⟨ctime,hcGlobal,hcReloc⟩ := machineSteps_relocate preC constOneMachinePrefix
    (negateAddInstructions++relocateProgram 59 addWordsMachinePrefix++tail) 22 hpreC o
    (5*B+25+(if B=0 then 1 else 4)) cf cr hcrun onePrepared.elapsed
  have hcentry : cf.relocate 22 onePrepared.elapsed=onePrepared := rfl
  rw [hcentry] at hcGlobal
  let actualOne := cr.relocate 22 ctime
  have hcRun : machineSteps (negateMachinePrefix++tail) o (5*B+25+(if B=0 then 1 else 4)) onePrepared=some actualOne := by
    simpa only [preC,negateMachinePrefix,List.append_assoc] using hcGlobal
  have cm (i : ℕ) (hi : i∉negateScratch) (hout : i < U ∨ U+B ≤ i)
      (hrec : i < G+3*B ∨ G+3*B+6 ≤ i) : actualOne.memory i=actualNot.memory i := by
    change cr.memory i=actualNot.memory i
    rw [hcmem i (not_mem_negateScratch_const i hi) hout hrec]
    exact negateOneResult_memory actualNot i hi
  have cmeta (i : ℕ) (hi : i∈[19,20,23,30,31]) : actualOne.memory i=s.memory i := by
    obtain ⟨hnot,hlo⟩ := negate_metadata_indices i hi
    rw [cm i hnot (Or.inl (by omega)) (Or.inl (by omega))]
    exact nmeta i hi
  have hcPc : actualOne.pc=55 := by change 22+cr.pc=55; omega
  let addPrepared := negateAddResult actualOne
  let preA := preC++relocateProgram 22 constOneMachinePrefix++negateAddInstructions
  have hpreA : preA.length=59 := by
    simp [preA,hpreC,constOneMachinePrefix_length,negateAddInstructions]
  have haddRun : machineSteps (negateMachinePrefix++tail) o 4 actualOne=some addPrepared := by
    have hlen : (preC++relocateProgram 22 constOneMachinePrefix).length=55 := by
      simp [hpreC,constOneMachinePrefix_length]
    have h := machineSteps_negate_add_prepare (preC++relocateProgram 22 constOneMachinePrefix)
      (relocateProgram 59 addWordsMachinePrefix++tail) hlen o actualOne hcPc hch
    simpa only [preC,negateMachinePrefix,List.append_assoc] using h
  let af := {addPrepared with pc:=0,elapsed:=0}
  have hleft (i : Fin B) : af.memory (T+i.val)=n+i.val := by
    rw [show af.memory (T+i.val)=actualOne.memory (T+i.val) from
      negateAddResult_memory actualOne _ (not_mem_negateScratch _ (by omega)),
      cm _ (not_mem_negateScratch _ (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hnpost.outputs_eq i
  have hright (i : Fin B) : af.memory (U+i.val)=n+B+(signedBits B 1 i).toNat := by
    rw [show af.memory (U+i.val)=actualOne.memory (U+i.val) from
      negateAddResult_memory actualOne _ (not_mem_negateScratch _ (by omega))]
    exact hcOutputs i
  obtain ⟨ar,harun,hapost,hacost⟩ := machineSteps_addWords [] o B T U O (G+3*B+6) (n+B+2) cap
    (fun i => n+i.val) (fun i => n+B+(signedBits B 1 i).toNat) af rfl hch
      (by simp [af,addPrepared,negateAddResult,MachineState.write,cmeta,hTmem,hBmem])
      (by simp [af,addPrepared,negateAddResult,MachineState.write,cmeta,hUmem,hBmem])
      (by simp [af,addPrepared,negateAddResult,MachineState.write,cmeta,hOmem,hBmem])
      (by simp [af,addPrepared,negateAddResult,MachineState.write,cmeta,hBmem])
      (by simpa [af,addPrepared,negateAddResult,MachineState.write,actualOne,MachineState.relocate] using hc8)
      (by simpa [af,addPrepared,negateAddResult,MachineState.write,actualOne,MachineState.relocate] using hc12)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr hUO) (by omega) (by omega) hleft hright
      (fun i => by have hi:=i.isLt; omega)
      (fun i => by have hi:=Bool.toNat_le (signedBits B 1 i); omega)
  simp only [List.append_nil] at harun
  obtain ⟨atime,haGlobal,haReloc⟩ := machineSteps_relocate preA addWordsMachinePrefix tail 59 hpreA o
    (194*B+14) af ar harun addPrepared.elapsed
  have haentry : af.relocate 59 addPrepared.elapsed=addPrepared := rfl
  rw [haentry] at haGlobal
  let result := ar.relocate 59 atime
  have haRun : machineSteps (negateMachinePrefix++tail) o (194*B+14) addPrepared=some result := by
    simpa only [preA,preC,negateMachinePrefix,List.append_assoc] using haGlobal
  have am (i : ℕ) (hi : i∉negateScratch) (hrec : i < G+3*B+6 ∨ G+51*B+9 ≤ i)
      (hout : i < O ∨ O+B ≤ i) : result.memory i=actualOne.memory i := by
    change ar.memory i=actualOne.memory i
    rw [hapost.memory_eq i (not_mem_negateScratch_add i hi) (by omega) hout]
    exact negateAddResult_memory actualOne i hi
  have fullmem (i : ℕ) (hi : i∉negateScratch) (hrec : i < G ∨ G+51*B+9 ≤ i)
      (hT : i < T ∨ T+B ≤ i) (hU : i < U ∨ U+B ≤ i) (hO : i < O ∨ O+B ≤ i) : result.memory i=s.memory i := by
    rw [am i hi (by omega) hO,cm i hi hU (by omega)]
    exact nm i hi (by omega) hT
  refine ⟨result,?_,?_,?_⟩
  · have hfuel : 213*B+52+(if B=0 then 1 else 4)=
        3+(14*B+4)+2+(5*B+25+(if B=0 then 1 else 4))+4+(194*B+14) := by omega
    rw [hfuel,machineSteps_add,machineSteps_add,machineSteps_add,machineSteps_add,machineSteps_add,
      hinitRun,Option.bind_some,hnRun,Option.bind_some,honeRun,Option.bind_some,hcRun,Option.bind_some,
      haddRun,Option.bind_some]
    exact haRun
  · refine ⟨?_,hapost.halted_eq,?_,?_,?_,?_,?_,?_,?_,hapost.input_eq.trans (hci.trans hnpost.input_eq),
      hapost.answer_eq.trans (hca.trans hnpost.answer_eq),hapost.output_eq.trans (hco.trans hnpost.output_eq),
      hapost.query_eq.trans (hcq.trans hnpost.query_eq),hapost.history_eq.trans (hchist.trans hnpost.history_eq),fullmem⟩
    · change 59+ar.pc=266
      rw [hapost.pc_eq]
    · change ar.memory 8=_
      rw [hapost.wire_eq]
      omega
    · change ar.memory 12=_
      rw [hapost.pointer_eq]
      omega
    · apply negateWordRecords_of_phases B G n inputs result.memory
      · intro i hi
        have hiB : i < 3*B := by simpa only [notWordRecords_length] using hi
        rw [am _ (not_mem_negateScratch _ (by omega)) (Or.inl (by omega)) (Or.inr (by omega)),
          cm _ (not_mem_negateScratch _ (by omega)) (Or.inr (by omega)) (Or.inl (by omega))]
        exact hnpost.records_eq i hi
      · intro i
        rw [am _ (not_mem_negateScratch _ (by omega)) (Or.inl (by omega)) (Or.inr (by omega))]
        exact hcRecords i
      · intro i hi
        exact hapost.records_eq i hi
    · intro i
      change ar.memory (O+i.val)=_
      rw [hapost.sums_eq]
    · intro i
      rw [fullmem _ (not_mem_negateScratch _ (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hinputs i
    · intro i
      have hsmall : i.val < 4 := i.isLt
      have hnot : i.val∉negateScratch := by
        simp only [negateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        omega
      exact fullmem _ hnot (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    · intro i hi
      obtain ⟨hnot,hlo⟩ := negate_metadata_indices i hi
      exact fullmem i hnot (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · have hK := wordLength_pos cap
    have hBC := wordLength_mono (show B ≤ cap by omega)
    have hLC := wordLength_mono (show L ≤ cap by omega)
    have hTC := wordLength_mono (show T ≤ cap by omega)
    have hUC := wordLength_mono (show U ≤ cap by omega)
    have hOC := wordLength_mono (show O ≤ cap by omega)
    have hinitCost : negateInitCost s ≤ 42*wordLength cap := by
      simp only [negateInitCost,hLmem,hTmem,hBmem]
      omega
    have honeCost : negateOneCost actualNot ≤ 42*wordLength cap := by
      simp only [negateOneCost,nmeta 20 (by simp),nmeta 30 (by simp),hBmem,hUmem]
      omega
    have haddCost : negateAddCost actualOne ≤ 110*wordLength cap := by
      simp only [negateAddCost,cmeta 23 (by simp),cmeta 30 (by simp),cmeta 31 (by simp),
        cmeta 20 (by simp),hTmem,hUmem,hOmem,hBmem]
      omega
    have hdelta : (if B=0 then 1 else 4) ≤ 4 := by split  <;> omega
    have hBW := Nat.le_mul_of_pos_right B hK
    change nr.elapsed ≤ 0+400*B*wordLength cap+46 at hncost
    change cr.elapsed ≤ 0+2000*(B+1)*wordLength cap at hccost
    change ar.elapsed ≤ 0+23000*(B+1)*wordLength cap at hacost
    change ntime+0 ≤ s.elapsed+negateInitCost s+nr.elapsed+(14*B+4)*(3*wordLength 3) at hnReloc
    change ctime+0 ≤ ntime+negateOneCost actualNot+cr.elapsed+(5*B+25+(if B=0 then 1 else 4))*(3*wordLength 22) at hcReloc
    change atime+0 ≤ ctime+negateAddCost actualOne+ar.elapsed+(194*B+14)*(3*wordLength 59) at haReloc
    rw [show wordLength 3=2 from rfl] at hnReloc
    rw [show wordLength 22=5 from rfl] at hcReloc
    rw [show wordLength 59=6 from rfl] at haReloc
    change atime ≤ _
    nlinarith only [hnReloc,hcReloc,haReloc,hncost,hccost,hacost,hinitCost,honeCost,haddCost,hdelta,hK,hBW]

/-- Actual generated RAM and output references are those of the same existing typed source splice. -/
theorem machineSteps_negateWord_splice (tail : Program) (o : Oracle) {m n : ℕ}
    (base : GateChain m n) (B L T U O G cap : ℕ) (wiring : Fin B → Fin n) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hUmem : s.memory 30=U) (hOmem : s.memory 31=O) (hnmem : s.memory 8=n) (hGmem : s.memory 12=G)
    (hL : 32 ≤ L) (hLT : L+B ≤ T) (hTU : T+B ≤ U) (hUO : U+B ≤ O) (hOG : O+B ≤ G)
    (hGC : G+51*B+9 ≤ cap) (hnC : n+17*B+3 ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val) :
    ∃ result,
      machineSteps (negateMachinePrefix++tail) o (213*B+52+(if B=0 then 1 else 4)) s=some result ∧
      NegateWordPost s result B L T U O G n (fun i => (wiring i).val) ∧
      result.elapsed ≤ s.elapsed+60000*(B+1)*wordLength cap ∧
      (∀ i, i < 51*B+9 →
        ((base.splice (BooleanCircuit.negateWord B).chain wiring).1.ramWords)[base.ramWords.length+i]?=
          some (result.memory (G+i))) ∧
      (∀ i : Fin B, result.memory (O+i.val)=
        ((base.splice (BooleanCircuit.negateWord B).chain wiring).2 ((BooleanCircuit.negateWord B).outputs i)).val) := by
  have hvalues (i : Fin B) : (wiring i).val ≤ cap := by have hi := (wiring i).isLt; omega
  obtain ⟨result,hr,hpost,hcost⟩ := machineSteps_negateWord tail o s B L T U O G n cap
    (fun i => (wiring i).val) hp hh hLmem hBmem hTmem hUmem hOmem hnmem hGmem
    hL hLT hTU hUO hOG hGC hnC hinputs hvalues
  refine ⟨result,hr,hpost,hcost,?_,?_⟩
  · intro i hi
    rw [GateChain.splice_negateWord_ramWords,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    have hlen : i < (negateWordRecords B n (fun j => (wiring j).val)).length := by
      simpa only [negateWordRecords_length] using hi
    rw [List.getElem?_eq_getElem hlen,hpost.records_eq i hlen]
  · intro i
    rw [hpost.outputs_eq,GateChain.splice_negateWord_output]

end Autoformalization.ReLUQuadrature
