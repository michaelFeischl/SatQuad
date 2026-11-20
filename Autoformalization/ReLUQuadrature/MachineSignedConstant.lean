module

public import Autoformalization.ReLUQuadrature.MachineSignedConstantMemory
import Mathlib.Tactic.Linarith

/-! Actual two-gate source shifted integer constants, without constructing a huge residue integer. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Real source sign/magnitude registers produce all exact shifted constant references. -/
theorem machineSteps_signedConstant (tail : Program) (o : Oracle) (s : MachineState)
    (B q O G n cap : ℕ) (z : ℤ) (hp : s.pc=0) (hh : s.halted=false)
    (hB : s.memory 20=B) (hq : s.memory 22=q) (hOreg : s.memory 23=O)
    (hsign : s.memory 24=(decide (z<0)).toNat) (hmag : s.memory 25=z.natAbs)
    (hnreg : s.memory 8=n) (hG : s.memory 12=G) (hqB : q≤B)
    (hO : 32 ≤ O) (hOG : O+B ≤ G) (hcap : G+6 ≤ cap) (hncap : n+2 ≤ cap) :
    ∃ r,
      machineSteps (signedConstantPrefix++tail) o (10*B+9*(B-q)+40+(if B=0 then 1 else 4)) s=some r ∧
      r.pc=60 ∧ r.halted=false ∧ r.memory 8=n+2 ∧ r.memory 12=G+6 ∧
      (∀ i : Fin 6, r.memory (G+i.val)=([0,0,0,0,1,0] : List ℕ)[i.val]) ∧
      (∀ i : Fin B, r.memory (O+i.val)=n+(signedBits B (z*(2 : ℤ)^q) i).toNat) ∧
      (∀ i, i∉signedConstantScratch → (i < O ∨ O+B≤ i) → (i < G ∨ G+6≤ i) → r.memory i=s.memory i) ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      r.elapsed≤s.elapsed+6000*(B+1)*(wordLength cap+wordLength z.natAbs) := by
  let initialized := signedConstantInitResult s
  let cf := {initialized with pc:=0,elapsed:=0}
  obtain ⟨c,hc,hcp,hch,hc8,hc12,_,hrecords,_,hci,hca,hco,hcq,hchist,hcmem,hccost⟩ :=
    machineSteps_constOne [] o cf B O G n cap rfl hh
      (by simp [cf,initialized,signedConstantInitResult,MachineState.write,hB])
      (by simp [cf,initialized,signedConstantInitResult,MachineState.write,hOreg])
      (by simpa [cf,initialized,signedConstantInitResult,MachineState.write] using hnreg)
      (by simpa [cf,initialized,signedConstantInitResult,MachineState.write] using hG)
      hO (by omega) (Or.inl hOG) (by omega) hcap hncap
  simp only [List.append_nil] at hc
  let ctail := signedConstantFillSetup++relocateProgram 39 fillPrefix++signedConstantBitSetup++
    relocateProgram 50 bitReferencesPrefix++tail
  obtain ⟨ce,hcGlobal,hcReloc⟩ := machineSteps_relocate signedConstantInit constOneMachinePrefix
    ctail 3 rfl o (5*B+25+(if B=0 then 1 else 4)) cf c hc initialized.elapsed
  have hcEntry : cf.relocate 3 initialized.elapsed=initialized := rfl
  rw [hcEntry] at hcGlobal
  let actualOne := c.relocate 3 ce
  have hcRun : machineSteps (signedConstantPrefix++tail) o (5*B+25+(if B=0 then 1 else 4)) initialized=some actualOne := by
    simpa only [signedConstantPrefix,signedConstantBeforeBits,signedConstantBeforeFill,ctail,List.append_assoc] using hcGlobal
  have hinitRun : machineSteps (signedConstantPrefix++tail) o 3 s=some initialized := by
    simpa only [signedConstantPrefix,signedConstantBeforeBits,signedConstantBeforeFill,ctail,List.append_assoc] using
      machineSteps_signedConstant_init (relocateProgram 3 constOneMachinePrefix++ctail) o s hp hh
  have cm (i : ℕ) (hi : i∉constOneScratch) (hout : i < O ∨ O+B≤ i) (hrec : i < G ∨ G+6≤ i) :
      actualOne.memory i=initialized.memory i := hcmem i hi hout hrec
  have cmeta (i : ℕ) (hi : i∈[20,22,23,24,25]) : actualOne.memory i=s.memory i := by
    obtain ⟨hnot,hlo⟩ := signedConstant_meta_indices i hi
    rw [cm i (signedConstant_not_mem_const i hnot) (Or.inl (by omega)) (Or.inl (by omega))]
    exact signedConstantInitResult_memory s i hnot
  have c21 : actualOne.memory 21=n := by
    rw [cm 21 (by decide) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hnreg
  have cpc : actualOne.pc=36 := by change 3+c.pc=36; omega
  let fillPrepared := signedConstantFillResult actualOne
  let ff := {fillPrepared with pc:=0,elapsed:=0}
  have f4 : ff.memory 4=B := by simp [ff,fillPrepared,signedConstantFillResult,MachineState.write,cmeta,hB]
  have f5 : ff.memory 5=O := by simp [ff,fillPrepared,signedConstantFillResult,MachineState.write,cmeta,hOreg]
  have f6 : ff.memory 6=n := by simp [ff,fillPrepared,signedConstantFillResult,MachineState.write,c21]
  obtain ⟨f,hf,hfp,hfh,_,_,_,_,hfi,hfa,hfo,hfq,hfhist,hfcells,_,hfoutside,hfcost⟩ :=
    machineSteps_fill_spec [] o ff B O n cap hO (by omega) (by omega)
  have hfe : fillEntry ff B O n=ff := by
    rw [←f4,←f5,←f6]
    exact fillEntry_eq_self ff rfl hch
  rw [hfe,List.append_nil] at hf
  obtain ⟨fe,hfGlobal,hfReloc⟩ := machineSteps_relocate signedConstantBeforeFill fillPrefix
    (signedConstantBitSetup++relocateProgram 50 bitReferencesPrefix++tail) 39 signedConstantBeforeFill_length
    o (5*B+2) ff f hf fillPrepared.elapsed
  have hfEntry : ff.relocate 39 fillPrepared.elapsed=fillPrepared := rfl
  rw [hfEntry] at hfGlobal
  let actualFill := f.relocate 39 fe
  have hfRun : machineSteps (signedConstantPrefix++tail) o (5*B+2) fillPrepared=some actualFill := by
    simpa only [signedConstantPrefix,signedConstantBeforeBits,List.append_assoc] using hfGlobal
  have hfillPrep : machineSteps (signedConstantPrefix++tail) o 3 actualOne=some fillPrepared := by
    have hlen : (signedConstantInit++relocateProgram 3 constOneMachinePrefix).length=36 := by decide
    simpa only [signedConstantPrefix,signedConstantBeforeBits,signedConstantBeforeFill,List.append_assoc] using
      machineSteps_signedConstant_fillSetup (signedConstantInit++relocateProgram 3 constOneMachinePrefix)
        (relocateProgram 39 fillPrefix++signedConstantBitSetup++relocateProgram 50 bitReferencesPrefix++tail)
        hlen o actualOne cpc hch
  have fm (i : ℕ) (hi : i < 4 ∨ 7 < i) (hout : i < O ∨ O+B≤ i) :
      actualFill.memory i=actualOne.memory i := by
    change f.memory i=actualOne.memory i
    rw [hfoutside i hi hout]
    simp [ff,fillPrepared,signedConstantFillResult,MachineState.write,
      show i≠4 by omega,show i≠5 by omega,show i≠6 by omega]
  have fmeta (i : ℕ) (hi : i∈[20,22,23,24,25]) : actualFill.memory i=s.memory i := by
    obtain ⟨hnot,hlo⟩ := signedConstant_meta_indices i hi
    rw [fm i (signedConstant_fill_frame i hnot) (Or.inl (by omega))]
    exact cmeta i hi
  have f21 : actualFill.memory 21=n := (fm 21 (by decide) (Or.inl (by omega))).trans c21
  have fpc : actualFill.pc=45 := by change 39+f.pc=45; omega
  let bitPrepared := signedConstantBitResult actualFill
  let bf := {bitPrepared with pc:=0,elapsed:=0}
  let a := z.natAbs-(decide (z<0)).toNat
  have b4 : bf.memory 4=B-q := by simp [bf,bitPrepared,signedConstantBitResult,MachineState.write,fmeta,hB,hq]
  have b5 : bf.memory 5=O+(B-q) := by simp [bf,bitPrepared,signedConstantBitResult,MachineState.write,fmeta,hB,hq,hOreg]
  have b6 : bf.memory 6=a := by simp [bf,bitPrepared,signedConstantBitResult,MachineState.write,fmeta,hmag,hsign,a]
  have b17 : bf.memory 17=n := by simp [bf,bitPrepared,signedConstantBitResult,MachineState.write,f21]
  have b24 : bf.memory 24=(decide (z<0)).toNat := by
    simp [bf,bitPrepared,signedConstantBitResult,MachineState.write,fmeta,hsign]
  obtain ⟨b,hb,hbp,hbh,_,_,_,_,_,_,hbcells,hboutside,hbi,hba,hbo,hbq,hbhist,hbcost⟩ :=
    machineSteps_bitReferences [] o bf (B-q) O a n cap (decide (z<0)) rfl hfh
      b4 b5 b6 b17 b24 hO (by omega) (by omega)
  simp only [List.append_nil] at hb
  obtain ⟨be,hbGlobal,hbReloc⟩ := machineSteps_relocate signedConstantBeforeBits bitReferencesPrefix
    tail 50 signedConstantBeforeBits_length o (9*(B-q)+2) bf b hb bitPrepared.elapsed
  have hbEntry : bf.relocate 50 bitPrepared.elapsed=bitPrepared := rfl
  rw [hbEntry] at hbGlobal
  let result := b.relocate 50 be
  have hbitPrep : machineSteps (signedConstantPrefix++tail) o 5 actualFill=some bitPrepared := by
    have hlen : (signedConstantBeforeFill++relocateProgram 39 fillPrefix).length=45 := by decide
    simpa only [signedConstantPrefix,signedConstantBeforeBits,List.append_assoc] using
      machineSteps_signedConstant_bitSetup (signedConstantBeforeFill++relocateProgram 39 fillPrefix)
        (relocateProgram 50 bitReferencesPrefix++tail) hlen o actualFill fpc hfh
  have bm (i : ℕ) (hi : i∉signedConstantScratch) (hout : i < O ∨ O+(B-q)≤ i) :
      result.memory i=actualFill.memory i := by
    have h4' : i≠4 := by intro h; subst i; exact hi (by decide)
    have h5' : i≠5 := by intro h; subst i; exact hi (by decide)
    have h6' : i≠6 := by intro h; subst i; exact hi (by decide)
    have h7' : i≠7 := by intro h; subst i; exact hi (by decide)
    have h9' : i≠9 := by intro h; subst i; exact hi (by decide)
    change b.memory i=actualFill.memory i
    rw [hboutside i h4' h5' h6' h7' h9' hout]
    exact signedConstantBitResult_memory actualFill i hi
  have blow (i : ℕ) (hi : i=8 ∨ i=12) : result.memory i=actualFill.memory i := by
    rcases hi with rfl | rfl
    all_goals
      change b.memory _=actualFill.memory _
      rw [hboutside _ (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
      simp [bf,bitPrepared,signedConstantBitResult,MachineState.write]
  refine ⟨result,?_,?_,hbh,?_,?_,?_,?_,?_,hbi.trans (hfi.trans hci),hba.trans (hfa.trans hca),
    hbo.trans (hfo.trans hco),hbq.trans (hfq.trans hcq),hbhist.trans (hfhist.trans hchist),?_⟩
  · rw [show 10*B+9*(B-q)+40+(if B=0 then 1 else 4)=
        3+(5*B+25+(if B=0 then 1 else 4))+3+(5*B+2)+5+(9*(B-q)+2) by omega,
      machineSteps_add,machineSteps_add,machineSteps_add,machineSteps_add,machineSteps_add,
      hinitRun,Option.bind_some,hcRun,Option.bind_some,hfillPrep,Option.bind_some,hfRun,
      Option.bind_some,hbitPrep,Option.bind_some]
    exact hbGlobal
  · change 50+b.pc=60; omega
  · rw [blow 8 (by decide),fm 8 (by decide) (Or.inl (by omega))]
    exact hc8
  · rw [blow 12 (by decide),fm 12 (by decide) (Or.inl (by omega))]
    exact hc12
  · intro i
    rw [bm _ (not_mem_signedConstantScratch _ (by omega)) (Or.inr (by omega)),
      fm _ (Or.inr (by omega)) (Or.inr (by omega))]
    exact hrecords i
  · intro i
    by_cases hi : i.val<B-q
    · have hw := hbcells ⟨i.val,hi⟩
      rw [signedConstant_reference B q z ⟨i.val,hi⟩] at hw
      exact hw
    · rw [signedConstant_padding B q z i (by omega),Bool.toNat_false,Nat.add_zero,
        bm _ (not_mem_signedConstantScratch _ (by omega)) (Or.inr (by omega))]
      exact hfcells i
  · intro i hi hout hrec
    rw [bm i hi (by omega),fm i (signedConstant_fill_frame i hi) hout,
      cm i (signedConstant_not_mem_const i hi) hout hrec]
    exact signedConstantInitResult_memory s i hi
  · let W := wordLength cap
    let V := wordLength z.natAbs
    have hW : 0<W := wordLength_pos _
    have hV : 0<V := wordLength_pos _
    have hBW : B≤B*W := Nat.le_mul_of_pos_right B hW
    have hBC := wordLength_mono (show B≤cap by omega)
    have hqC := wordLength_mono (show q≤cap by omega)
    have hOC := wordLength_mono (show O≤cap by omega)
    have hnC := wordLength_mono (show n≤cap by omega)
    have hD := wordLength_mono (show B-q≤cap by omega)
    have hsg : wordLength ((decide (z<0)).toNat)=1 := by cases decide (z<0) <;> rfl
    have haW : wordLength a≤V := wordLength_mono (Nat.sub_le _ _)
    have hinitCost : signedConstantInitCost s≤43*W := by
      simp only [signedConstantInitCost,hB,hOreg,hnreg]
      dsimp [W] at *
      omega
    have hfillCost : signedConstantFillCost actualOne≤69*W := by
      simp only [signedConstantFillCost,cmeta 20 (by simp),cmeta 23 (by simp),hB,hOreg,c21]
      dsimp [W] at *
      omega
    have hbitCost : signedConstantBitCost actualFill≤130*W+V := by
      simp only [signedConstantBitCost,fmeta 20 (by simp),fmeta 22 (by simp),fmeta 23 (by simp),
        fmeta 25 (by simp),fmeta 24 (by simp),hB,hq,hOreg,hmag,hsign,f21,hsg]
      dsimp [W,V] at *
      omega
    have hdcost : 200*(B-q+1)*(W+wordLength a)≤200*(B+1)*(W+V) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 200 (by omega)) (Nat.add_le_add_left haW W)
    have hdelta : (if B=0 then 1 else 4)≤4 := by split <;> omega
    change c.elapsed≤0+2000*(B+1)*W at hccost
    change f.elapsed≤0+100*(B+1)*W at hfcost
    change b.elapsed≤0+200*(B-q+1)*(W+wordLength a) at hbcost
    change ce+0≤s.elapsed+signedConstantInitCost s+c.elapsed+(5*B+25+(if B=0 then 1 else 4))*(3*wordLength 3) at hcReloc
    change fe+0≤ce+signedConstantFillCost actualOne+f.elapsed+(5*B+2)*(3*wordLength 39) at hfReloc
    change be+0≤fe+signedConstantBitCost actualFill+b.elapsed+(9*(B-q)+2)*(3*wordLength 50) at hbReloc
    rw [show wordLength 3=2 from rfl] at hcReloc
    rw [show wordLength 39=6 from rfl] at hfReloc
    rw [show wordLength 50=6 from rfl] at hbReloc
    change be≤s.elapsed+6000*(B+1)*(W+V)
    nlinarith only [hcReloc,hfReloc,hbReloc,hccost,hfcost,hbcost,hdcost,hinitCost,hfillCost,hbitCost,
      hdelta,hW,hV,hBW,Nat.sub_le B q]

/-- The emitted gates and output references are precisely the existing source constBits splice. -/
theorem machineSteps_signedConstant_splice (tail : Program) (o : Oracle) {m n P : ℕ}
    (base : GateChain m n) (wiring : Fin P → Fin n) (s : MachineState)
    (B q O G cap : ℕ) (z : ℤ) (hp : s.pc=0) (hh : s.halted=false)
    (hB : s.memory 20=B) (hq : s.memory 22=q) (hOreg : s.memory 23=O)
    (hsign : s.memory 24=(decide (z<0)).toNat) (hmag : s.memory 25=z.natAbs)
    (hnreg : s.memory 8=n) (hG : s.memory 12=G) (hqB : q≤B)
    (hO : 32 ≤ O) (hOG : O+B ≤ G) (hcap : G+6 ≤ cap) (hncap : n+2 ≤ cap) :
    ∃ r,
      machineSteps (signedConstantPrefix++tail) o (10*B+9*(B-q)+40+(if B=0 then 1 else 4)) s=some r ∧
      r.pc=60 ∧ r.halted=false ∧ r.memory 8=n+2 ∧ r.memory 12=G+6 ∧
      (∀ i, i < 6 →
        (base.splice (BooleanCircuit.constBits P B (signedBits B (z*(2 : ℤ)^q))).chain wiring).1.ramWords[base.ramWords.length+i]?=
          some (r.memory (G+i))) ∧
      (∀ i : Fin B, r.memory (O+i.val)=
        ((base.splice (BooleanCircuit.constBits P B (signedBits B (z*(2 : ℤ)^q))).chain wiring).2
          ((BooleanCircuit.constBits P B (signedBits B (z*(2 : ℤ)^q))).outputs i)).val) ∧
      (∀ i, i∉signedConstantScratch → (i < O ∨ O+B≤ i) → (i < G ∨ G+6≤ i) → r.memory i=s.memory i) ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      r.elapsed≤s.elapsed+6000*(B+1)*(wordLength cap+wordLength z.natAbs) := by
  obtain ⟨r,hr,hrp,hrh,hr8,hr12,hrecords,houtputs,hmem,hi,ha,ho,hqr,hhist,hcost⟩ :=
    machineSteps_signedConstant tail o s B q O G n cap z hp hh hB hq hOreg hsign hmag hnreg hG hqB hO hOG hcap hncap
  refine ⟨r,hr,hrp,hrh,hr8,hr12,?_,?_,hmem,hi,ha,ho,hqr,hhist,hcost⟩
  · intro i hi
    rw [GateChain.splice_constBits_ramWords,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (show i < ([0,0,0,0,1,0] : List ℕ).length from hi),hrecords ⟨i,hi⟩]
  · intro i
    rw [GateChain.splice_constBits_output]
    exact houtputs i

end Autoformalization.ReLUQuadrature
