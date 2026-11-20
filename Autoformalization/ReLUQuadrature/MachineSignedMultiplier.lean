module

public import Autoformalization.ReLUQuadrature.MachineSignedMultiplierMemory
import Mathlib.Tactic.Linarith

/-! Actual signed coefficient compilation from canonical parameter RAM and typed input references. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The fixed program loads both canonical parameter cells itself and conditionally emits real negation. -/
theorem machineSteps_signedMultiplier (tail : Program) (o : Oracle) {m n B : ℕ}
    (base : GateChain m n) (wiring : Fin B → Fin n) (s : MachineState)
    (z : ℤ) (P L T O NT NU A G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hPmem : s.memory 1=P) (hNTmem : s.memory 2=NT) (hNUmem : s.memory 3=NU)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hOmem : s.memory 31=O) (hAmem : s.memory 30=A) (hnmem : s.memory 8=n) (hGmem : s.memory 12=G)
    (hsign : s.memory P=(decide (z<0)).toNat) (hmag : s.memory (P+1)=z.natAbs)
    (hP : 32 ≤ P) (hPL : P+2 ≤ L) (hLT : L+B ≤ T) (hTO : T+B ≤ O)
    (hONT : O+B ≤ NT) (hNTNU : NT+B ≤ NU) (hNUA : NU+2*B ≤ A)
    (hAG : A+z.natAbs.bits.length ≤ G)
    (hGC : G+3*(BooleanCircuit.signedMultiplier B z).gateCount ≤ cap)
    (hnC : n+(BooleanCircuit.signedMultiplier B z).gateCount ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (signedMultiplierPrefix++tail) o (signedMultiplierFuel B z) s=some result ∧
      SignedMultiplierPost s result base wiring z P L T O NT NU A G ∧
      result.elapsed ≤ s.elapsed+3000*wordLength z.natAbs^2+
        200000*(B+1)*(z.natAbs.bits.length+1)*wordLength cap := by
  let c := BooleanCircuit.constantMultiplier B z.natAbs.bits
  have hcounts : c.gateCount ≤ (BooleanCircuit.signedMultiplier B z).gateCount := by
    rw [signedMultiplier_gateCount]
    exact Nat.le_add_right _ _
  let initialized := signedMultiplierInitResult s
  let uf := {initialized with pc:=0,elapsed:=0}
  have initMeta (i : ℕ) (hi : i≠18) (hi' : i≠22) : initialized.memory i=s.memory i := by
    simp [initialized,signedMultiplierInitResult,MachineState.write,hi,hi']
  have uinputs (i : Fin B) : uf.memory (L+i.val)=(wiring i).val := by
    change initialized.memory (L+i.val)=_
    rw [initMeta _ (by omega) (by omega)]
    exact hinputs i
  obtain ⟨u,hu,up,ucost⟩ := machineSteps_unsignedMultiplier [] o base wiring uf z.natAbs L T O A G cap rfl hh
    (by simp [uf,initialized,signedMultiplierInitResult,MachineState.write,hPmem,hmag])
    (by exact (initMeta 19 (by decide) (by decide)).trans hLmem)
    (by exact (initMeta 20 (by decide) (by decide)).trans hBmem)
    (by exact (initMeta 23 (by decide) (by decide)).trans hTmem)
    (by exact (initMeta 31 (by decide) (by decide)).trans hOmem)
    (by exact (initMeta 30 (by decide) (by decide)).trans hAmem)
    (by exact (initMeta 8 (by decide) (by decide)).trans hnmem)
    (by exact (initMeta 12 (by decide) (by decide)).trans hGmem)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hAG
    (Or.inl hLT) (Or.inr (by omega)) (Or.inr hTO)
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (by change G+3*c.gateCount ≤ cap; omega) (by change n+c.gateCount ≤ cap; omega) uinputs
  simp only [List.append_nil] at hu
  change machineSteps unsignedMultiplierPrefix o (unsignedMultiplierFuel B z.natAbs) uf=some u at hu
  let usuffix := signedMultiplierSign++signedMultiplierPrepare++relocateProgram 286 negateMachinePrefix++
    [.copy 23 31]++tail
  obtain ⟨ue,huGlobal,huReloc⟩ := machineSteps_relocate signedMultiplierInit unsignedMultiplierPrefix
    usuffix 3 rfl o (unsignedMultiplierFuel B z.natAbs) uf u hu initialized.elapsed
  have huEntry : uf.relocate 3 initialized.elapsed=initialized := rfl
  rw [huEntry] at huGlobal
  let actualUnsigned := u.relocate 3 ue
  have huRun : machineSteps (signedMultiplierPrefix++tail) o (unsignedMultiplierFuel B z.natAbs)
      initialized=some actualUnsigned := by
    simpa only [signedMultiplierPrefix,signedMultiplierBeforeNegate,signedMultiplierBeforeSign,
      usuffix,List.append_assoc] using huGlobal
  have hiRun : machineSteps (signedMultiplierPrefix++tail) o 3 s=some initialized := by
    simpa only [signedMultiplierPrefix,signedMultiplierBeforeNegate,signedMultiplierBeforeSign,
      usuffix,List.append_assoc] using machineSteps_signedMultiplier_init
        (relocateProgram 3 unsignedMultiplierPrefix++usuffix) o s hp hh (by rw [hPmem]; exact hP)
  have um (i : ℕ) (hi : i < 4 ∨ 32 ≤ i)
      (hg : i<G ∨ G+3*c.gateCount ≤ i) (ht : i<T ∨ T+B ≤ i)
      (ho : i<O ∨ O+B ≤ i) (ha : i<A ∨ A+z.natAbs.bits.length ≤ i) :
      actualUnsigned.memory i=s.memory i := by
    change u.memory i=s.memory i
    rw [up.memory_eq i (signedMultiplier_unsigned_frame i hi) hg ht ho ha]
    exact signedMultiplierInitResult_memory s i hi
  have uh (i : Fin 4) : actualUnsigned.memory i.val=s.memory i.val := by
    rw [show actualUnsigned.memory i.val=u.memory i.val from rfl,up.headers_eq]
    exact signedMultiplierInitResult_memory s i.val (Or.inl i.isLt)
  have u1 : actualUnsigned.memory 1=P := (uh ⟨1,by decide⟩).trans hPmem
  have u2 : actualUnsigned.memory 2=NT := (uh ⟨2,by decide⟩).trans hNTmem
  have u3 : actualUnsigned.memory 3=NU := (uh ⟨3,by decide⟩).trans hNUmem
  have u20 : actualUnsigned.memory 20=B :=
    (up.metadata_eq 20 (by simp)).trans ((initMeta 20 (by decide) (by decide)).trans hBmem)
  have uSign : actualUnsigned.memory P=(decide (z<0)).toNat :=
    (um P (Or.inr hP) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans hsign
  have uPC : actualUnsigned.pc=280 := by change 3+u.pc=280; rw [up.pc_eq]
  have uCurrent : actualUnsigned.memory 23=T ∨ actualUnsigned.memory 23=O := by
    change u.memory 23=T ∨ u.memory 23=O
    rw [up.current_pointer_eq]
    rcases multiplierTables_pair z.natAbs.bits.reverse T O with h | h <;> rw [h] <;> simp
  have uCurrentLow : 32 ≤ actualUnsigned.memory 23 := by omega
  have uCurrentNT : actualUnsigned.memory 23+B ≤ NT := by omega
  let signedState := signedMultiplierSignResult actualUnsigned
  have hsRun : machineSteps (signedMultiplierPrefix++tail) o 2 actualUnsigned=some signedState := by
    have hprogram : signedMultiplierPrefix++tail=
        signedMultiplierBeforeSign++signedMultiplierSign++
          (signedMultiplierPrepare++relocateProgram 286 negateMachinePrefix++[.copy 23 31]++tail) := by
      simp only [signedMultiplierPrefix,signedMultiplierBeforeNegate,List.append_assoc]
    rw [hprogram]
    have hstep := machineSteps_signedMultiplier_sign signedMultiplierBeforeSign
      (signedMultiplierPrepare++relocateProgram 286 negateMachinePrefix++[.copy 23 31]++tail)
      signedMultiplierBeforeSign_length o actualUnsigned uPC up.halted_eq
    exact hstep
  have sm (i : ℕ) (hi : i≠24) : signedState.memory i=actualUnsigned.memory i := by
    simp [signedState,signedMultiplierSignResult,MachineState.write,hi]
  have partialRun : machineSteps (signedMultiplierPrefix++tail) o
      (unsignedMultiplierFuel B z.natAbs+5) s=some signedState := by
    rw [show unsignedMultiplierFuel B z.natAbs+5=3+unsignedMultiplierFuel B z.natAbs+2 by omega,
      machineSteps_add,machineSteps_add,hiRun,Option.bind_some,huRun,Option.bind_some]
    exact hsRun
  let W := wordLength cap
  let V := wordLength z.natAbs
  let K := (B+1)*(z.natAbs.bits.length+1)
  have hW : 0<W := wordLength_pos _
  have hV : 0<V := wordLength_pos _
  have hVW : V ≤ V^2 := by nlinarith only [hV]
  have hK : 1 ≤ K := Nat.mul_pos (by omega) (by omega)
  have hBW : B+1 ≤ K := Nat.le_mul_of_pos_right _ (by omega)
  have hKW : K ≤ K*W := Nat.le_mul_of_pos_right K hW
  have hWW : W ≤ K*W := Nat.le_mul_of_pos_left W hK
  have hinitCost : signedMultiplierInitCost s ≤ 44*W+V := by
    simp only [signedMultiplierInitCost,hPmem,hmag]
    have h1 := wordLength_mono (show P ≤ cap by omega)
    have h2 := wordLength_mono (show P+1 ≤ cap by omega)
    change 42+wordLength P+wordLength (P+1)+V ≤ _
    omega
  have hsignCost : signedMultiplierSignCost actualUnsigned ≤ 63*W := by
    simp only [signedMultiplierSignCost,u1,uSign]
    have hbit : wordLength ((decide (z<0)).toNat)=1 := by cases decide (z<0) <;> rfl
    rw [hbit]
    have h1 := wordLength_mono (show P ≤ cap by omega)
    omega
  have huf : unsignedMultiplierFuel B z.natAbs ≤ 400*K := by
    simpa only [K,Nat.mul_assoc] using unsignedMultiplierFuel_le B z.natAbs
  change u.elapsed ≤ 0+2000*wordLength z.natAbs^2+
    100000*(B+1)*(z.natAbs.bits.length+1)*wordLength cap at ucost
  have huCost : u.elapsed ≤ 2000*V^2+100000*K*W := by
    simpa only [K,V,W,Nat.mul_assoc,Nat.zero_add] using ucost
  change ue+0 ≤ s.elapsed+signedMultiplierInitCost s+u.elapsed+
    unsignedMultiplierFuel B z.natAbs*(3*wordLength 3) at huReloc
  rw [show wordLength 3=2 from rfl] at huReloc
  have hsCost : signedState.elapsed ≤ s.elapsed+2100*V^2+103000*K*W := by
    change ue+signedMultiplierSignCost actualUnsigned ≤ _
    nlinarith only [huCost,huReloc,hinitCost,hsignCost,huf,hKW,hWW,hVW]
  by_cases hz : z<0
  · have hsource : BooleanCircuit.signedMultiplier B z=(BooleanCircuit.negateWord B).compose c := by
      rw [BooleanCircuit.signedMultiplier,ite_eq_left hz]
    have hcount : (BooleanCircuit.signedMultiplier B z).gateCount=c.gateCount+17*B+3 := by
      rw [signedMultiplier_gateCount,ite_eq_left hz]
      change c.gateCount+(17*B+3)=c.gateCount+17*B+3
      omega
    have spc : signedState.pc=282 := by
      simp [signedState,signedMultiplierSignResult,u1,uSign,hz]
    let prepared := signedMultiplierPrepareResult signedState
    let nf := {prepared with pc:=0,elapsed:=0}
    have prepMeta (i : ℕ) (hi : i≠19) (hj : i≠23) (hk : i≠30) (hl : i≠31) :
        prepared.memory i=signedState.memory i := by
      simp [prepared,signedMultiplierPrepareResult,MachineState.write,hi,hj,hk,hl]
    have prepRun : machineSteps (signedMultiplierPrefix++tail) o 4 signedState=some prepared := by
      have hlen : (signedMultiplierBeforeSign++signedMultiplierSign).length=282 := by
        simp [signedMultiplierBeforeSign_length,signedMultiplierSign]
      have hprogram : signedMultiplierPrefix++tail=(signedMultiplierBeforeSign++signedMultiplierSign)++
          signedMultiplierPrepare++(relocateProgram 286 negateMachinePrefix++[.copy 23 31]++tail) := by
        simp only [signedMultiplierPrefix,signedMultiplierBeforeNegate,List.append_assoc]
      rw [hprogram]
      have hstep := machineSteps_signedMultiplier_prepare (signedMultiplierBeforeSign++signedMultiplierSign)
        (relocateProgram 286 negateMachinePrefix++[.copy 23 31]++tail) hlen o signedState spc up.halted_eq
      exact hstep
    let outputs := fun i : Fin B => ((base.splice c.chain wiring).2 (c.outputs i)).val
    have ninputs (i : Fin B) : nf.memory (actualUnsigned.memory 23+i.val)=outputs i := by
      change prepared.memory (actualUnsigned.memory 23+i.val)=_
      rw [signedMultiplierPrepareResult_memory signedState _ (Or.inr (by omega)),sm _ (by omega)]
      exact up.outputs_eq i
    have nvalues (i : Fin B) : outputs i ≤ cap := by
      have hi := ((base.splice c.chain wiring).2 (c.outputs i)).isLt
      change _ < n+c.gateCount at hi
      exact hi.le.trans ((Nat.add_le_add_left hcounts n).trans hnC)
    obtain ⟨v,hv,vp,vcost⟩ := machineSteps_negateWord [] o nf B (actualUnsigned.memory 23) NT NU (NU+B)
      (G+3*c.gateCount) (n+c.gateCount) cap outputs rfl up.halted_eq
      (by simp [nf,prepared,signedMultiplierPrepareResult,MachineState.write,sm])
      (by rw [prepMeta 20 (by decide) (by decide) (by decide) (by decide),sm 20 (by decide),u20])
      (by simp [nf,prepared,signedMultiplierPrepareResult,MachineState.write,sm,u2])
      (by simp [nf,prepared,signedMultiplierPrepareResult,MachineState.write,sm,u3])
      (by simp [nf,prepared,signedMultiplierPrepareResult,MachineState.write,sm,u3,u20])
      (by rw [prepMeta 8 (by decide) (by decide) (by decide) (by decide),sm 8 (by decide)]; exact up.wire_eq)
      (by rw [prepMeta 12 (by decide) (by decide) (by decide) (by decide),sm 12 (by decide)]; exact up.pointer_eq)
      uCurrentLow uCurrentNT hNTNU (by omega) (by omega) (by rw [hcount] at hGC; omega)
      (by rw [hcount] at hnC; omega) ninputs nvalues
    simp only [List.append_nil] at hv
    obtain ⟨ve,hvGlobal,hvReloc⟩ := machineSteps_relocate signedMultiplierBeforeNegate negateMachinePrefix
      ([.copy 23 31]++tail) 286 signedMultiplierBeforeNegate_length o
      (213*B+52+(if B=0 then 1 else 4)) nf v hv prepared.elapsed
    have hvEntry : nf.relocate 286 prepared.elapsed=prepared := rfl
    rw [hvEntry] at hvGlobal
    let actualNegate := v.relocate 286 ve
    have hvRun : machineSteps (signedMultiplierPrefix++tail) o
        (213*B+52+(if B=0 then 1 else 4)) prepared=some actualNegate := by
      simpa only [signedMultiplierPrefix,List.append_assoc] using hvGlobal
    have vpc : actualNegate.pc=552 := by change 286+v.pc=552; rw [vp.pc_eq]
    let result := signedMultiplierFinishResult actualNegate
    have hfRun : machineSteps (signedMultiplierPrefix++tail) o 1 actualNegate=some result := by
      have hlen : (signedMultiplierBeforeNegate++relocateProgram 286 negateMachinePrefix).length=552 := by
        simp [signedMultiplierBeforeNegate_length,negateMachinePrefix_length]
      have hprogram : signedMultiplierPrefix++tail=
          (signedMultiplierBeforeNegate++relocateProgram 286 negateMachinePrefix)++[.copy 23 31]++tail := by
        simp only [signedMultiplierPrefix,List.append_assoc]
      rw [hprogram]
      have hstep := machineSteps_signedMultiplier_finish
        (signedMultiplierBeforeNegate++relocateProgram 286 negateMachinePrefix) tail hlen o actualNegate vpc vp.halted_eq
      exact hstep
    have v31 : actualNegate.memory 31=NU+B := by
      rw [show actualNegate.memory 31=v.memory 31 from rfl,vp.metadata_eq 31 (by simp)]
      simp [nf,prepared,signedMultiplierPrepareResult,MachineState.write,sm,u3,u20]
    have r23 : result.memory 23=NU+B := by simp [result,signedMultiplierFinishResult,MachineState.write,v31]
    have vm (i : ℕ) (hi : i < 4 ∨ 32 ≤ i)
        (hg : i<G+3*c.gateCount ∨ G+3*c.gateCount+51*B+9 ≤ i)
        (ht : i<NT ∨ NT+B ≤ i) (hu : i<NU ∨ NU+2*B ≤ i) :
        result.memory i=actualUnsigned.memory i := by
      rw [signedMultiplierFinishResult_memory actualNegate i hi]
      change v.memory i=actualUnsigned.memory i
      rw [vp.memory_eq i (signedMultiplier_negate_frame i hi) hg ht (by omega) (by omega)]
      rw [signedMultiplierPrepareResult_memory signedState i hi,signedMultiplierSignResult_memory actualUnsigned i hi]
    have fm (i : ℕ) (hi : i < 4 ∨ 32 ≤ i)
        (hg : i<G ∨ G+3*(BooleanCircuit.signedMultiplier B z).gateCount ≤ i)
        (ht : i<T ∨ T+B ≤ i) (ho : i<O ∨ O+B ≤ i)
        (hnt : i<NT ∨ NT+B ≤ i) (hnu : i<NU ∨ NU+2*B ≤ i)
        (ha : i<A ∨ A+z.natAbs.bits.length ≤ i) : result.memory i=s.memory i := by
      rw [vm i hi (by rw [hcount] at hg; omega) hnt hnu]
      exact um i hi (by rw [hcount] at hg; omega) ht ho ha
    refine ⟨result,?_,?_,?_⟩
    · rw [signedMultiplierFuel,ite_eq_left hz,
        show unsignedMultiplierFuel B z.natAbs+5+(213*B+57+(if B=0 then 1 else 4))=
          (unsignedMultiplierFuel B z.natAbs+5)+4+(213*B+52+(if B=0 then 1 else 4))+1 by omega,
        machineSteps_add,machineSteps_add,machineSteps_add,partialRun,Option.bind_some,prepRun,
        Option.bind_some,hvRun,Option.bind_some]
      exact hfRun
    · refine ⟨rfl,vp.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,vp.input_eq.trans up.input_eq,
        vp.answer_eq.trans up.answer_eq,vp.output_eq.trans up.output_eq,vp.query_eq.trans up.query_eq,
        vp.history_eq.trans up.history_eq,fm⟩
      · change v.memory 8=_
        rw [vp.wire_eq,hcount]
        omega
      · change v.memory 12=_
        rw [vp.pointer_eq,hcount]
        omega
      · rw [ite_eq_left hz]
        exact r23
      · change v.memory 20=B
        rw [vp.metadata_eq 20 (by simp),prepMeta 20 (by decide) (by decide) (by decide) (by decide),sm 20 (by decide)]
        exact u20
      · intro i hi
        rw [hsource,GateChain.splice_negate_after_ramWords]
        have hlen := base.splice_circuit_ramWords_length c wiring
        by_cases hfirst : i<3*c.gateCount
        · rw [List.getElem?_append_left (by omega)]
          have he := up.records_eq i hfirst
          rw [he]
          congr 1
          exact (vm _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))).symm
        · rw [List.getElem?_append_right (by omega),hlen]
          have hidx : base.ramWords.length+i-(base.ramWords.length+3*c.gateCount)=i-3*c.gateCount := by omega
          rw [hidx,List.getElem?_eq_getElem (by rw [negateWordRecords_length]; rw [hcount] at hi; omega)]
          have he := vp.records_eq (i-3*c.gateCount) (by rw [negateWordRecords_length]; rw [hcount] at hi; omega)
          have ha : G+3*c.gateCount+(i-3*c.gateCount)=G+i := by omega
          rw [ha] at he
          rw [signedMultiplierFinishResult_memory actualNegate _ (Or.inr (by omega))]
          exact congrArg some he.symm
      · intro i
        rw [r23,hsource,GateChain.splice_negate_after_output,
          signedMultiplierFinishResult_memory actualNegate _ (Or.inr (by omega))]
        exact vp.outputs_eq i
      · intro i
        rw [fm _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
        exact hinputs i
      · intro i
        exact fm i.val (Or.inl i.isLt) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      · exact fm P (Or.inr hP) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      · exact fm (P+1) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    · have hprepCost : signedMultiplierPrepareCost signedState ≤ 121*W := by
        simp only [signedMultiplierPrepareCost,sm 23 (by decide),sm 2 (by decide),sm 3 (by decide),
          sm 20 (by decide),u2,u3,u20]
        have h0 := wordLength_mono (show actualUnsigned.memory 23 ≤ cap by omega)
        have h1 := wordLength_mono (show NT ≤ cap by omega)
        have h2 := wordLength_mono (show NU ≤ cap by omega)
        have h3 := wordLength_mono (show B ≤ cap by omega)
        omega
      have hfinishCost : 32+wordLength (actualNegate.memory 31) ≤ 33*W := by
        rw [v31]
        have h := wordLength_mono (show NU+B ≤ cap by omega)
        omega
      have hnf : 213*B+52+(if B=0 then 1 else 4) ≤ 270*(B+1) := by split <;> omega
      have hBW' : (B+1)*W ≤ K*W := Nat.mul_le_mul_right W hBW
      change v.elapsed ≤ 0+60000*(B+1)*W at vcost
      change ve+0 ≤ signedState.elapsed+signedMultiplierPrepareCost signedState+v.elapsed+
        (213*B+52+(if B=0 then 1 else 4))*(3*wordLength 286) at hvReloc
      rw [show wordLength 286=9 from rfl] at hvReloc
      calc
        result.elapsed ≤ s.elapsed+3000*V^2+200000*K*W := by
          change ve+32+wordLength (actualNegate.memory 31) ≤ _
          nlinarith only [hsCost,hprepCost,hfinishCost,vcost,hvReloc,hnf,hBW',hBW,hKW,hWW,Nat.zero_le (V^2)]
        _ = _ := by dsimp only [V,K,W]; ring
  · have hsource : BooleanCircuit.signedMultiplier B z=c := by
      rw [BooleanCircuit.signedMultiplier,ite_eq_right hz]
    have fm (i : ℕ) (hi : i < 4 ∨ 32 ≤ i)
        (hg : i<G ∨ G+3*(BooleanCircuit.signedMultiplier B z).gateCount ≤ i)
        (ht : i<T ∨ T+B ≤ i) (ho : i<O ∨ O+B ≤ i)
        (_hnt : i<NT ∨ NT+B ≤ i) (_hnu : i<NU ∨ NU+2*B ≤ i)
        (ha : i<A ∨ A+z.natAbs.bits.length ≤ i) : signedState.memory i=s.memory i := by
      rw [signedMultiplierSignResult_memory actualUnsigned i hi]
      rw [hsource] at hg
      exact um i hi hg ht ho ha
    refine ⟨signedState,?_,?_,?_⟩
    · simpa only [signedMultiplierFuel,ite_eq_right hz,Nat.add_zero] using partialRun
    · refine ⟨?_,up.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,up.input_eq,up.answer_eq,
        up.output_eq,up.query_eq,up.history_eq,fm⟩
      · simp [signedState,signedMultiplierSignResult,u1,uSign,hz]
      · rw [sm 8 (by decide),hsource]
        exact up.wire_eq
      · rw [sm 12 (by decide),hsource]
        exact up.pointer_eq
      · rw [sm 23 (by decide),ite_eq_right hz]
        exact up.current_pointer_eq
      · rw [sm 20 (by decide)]
        exact u20
      · intro i hi
        rw [hsource] at hi ⊢
        rw [sm _ (by omega)]
        exact up.records_eq i hi
      · intro i
        rw [sm 23 (by decide),sm _ (by omega),hsource]
        exact up.outputs_eq i
      · intro i
        rw [sm _ (by omega)]
        exact up.input_table_eq i
      · intro i
        rw [signedMultiplierSignResult_memory actualUnsigned i.val (Or.inl i.isLt)]
        exact uh i
      · exact fm P (Or.inr hP) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      · exact fm (P+1) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    · calc
        signedState.elapsed ≤ s.elapsed+3000*V^2+200000*K*W := by
          nlinarith only [hsCost,Nat.zero_le (V^2),Nat.zero_le (K*W)]
        _ = _ := by dsimp only [V,K,W]; ring

/-- Source coefficient precision absorbs all actual magnitude and gate-generation work. -/
theorem machineSteps_signedMultiplier_coefficient {p : ℕ+} (a : Coefficient p) (tail : Program) (o : Oracle) {m n B : ℕ}
    (base : GateChain m n) (wiring : Fin B → Fin n) (s : MachineState)
    (P L T O NT NU A G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hPmem : s.memory 1=P) (hNTmem : s.memory 2=NT) (hNUmem : s.memory 3=NU)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hOmem : s.memory 31=O) (hAmem : s.memory 30=A) (hnmem : s.memory 8=n) (hGmem : s.memory 12=G)
    (hsign : s.memory P=(decide (a.val<0)).toNat) (hmag : s.memory (P+1)=a.val.natAbs)
    (hP : 32 ≤ P) (hPL : P+2 ≤ L) (hLT : L+B ≤ T) (hTO : T+B ≤ O)
    (hONT : O+B ≤ NT) (hNTNU : NT+B ≤ NU) (hNUA : NU+2*B ≤ A)
    (hAG : A+a.val.natAbs.bits.length ≤ G)
    (hGC : G+3*(BooleanCircuit.signedMultiplier B a.val).gateCount ≤ cap)
    (hnC : n+(BooleanCircuit.signedMultiplier B a.val).gateCount ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val) (hpB : (p : ℕ) ≤ B) :
    ∃ result, machineSteps (signedMultiplierPrefix++tail) o (signedMultiplierFuel B a.val) s=some result ∧
      SignedMultiplierPost s result base wiring a.val P L T O NT NU A G ∧
      result.elapsed ≤ s.elapsed+2000000*(B*(p : ℕ))*wordLength cap := by
  obtain ⟨r,hr,hpost,hcost⟩ := machineSteps_signedMultiplier tail o base wiring s a.val P L T O NT NU A G cap
    hp hh hPmem hNTmem hNUmem hLmem hBmem hTmem hOmem hAmem hnmem hGmem hsign hmag
    hP hPL hLT hTO hONT hNTNU hNUA hAG hGC hnC hinputs
  refine ⟨r,hr,hpost,?_⟩
  have hwork := signedMultiplier_coefficient_work_le a B cap hpB
  omega

end Autoformalization.ReLUQuadrature
