module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsControls

/-! Actual signed weight compilation and copying to the next source term slot. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure NeuronTermProductPost {m N B : ℕ} (before after : MachineState)
    (base : GateChain m N) (wiring : Fin B → Fin N) (z : ℤ)
    (E D T O NT NU A G : ℕ) : Prop where
  pc_eq : after.pc=693
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+(BooleanCircuit.signedMultiplier B z).gateCount
  pointer_eq : after.memory 12=G+3*(BooleanCircuit.signedMultiplier B z).gateCount
  copy_end_eq : after.memory 6=D+B
  records_eq : ∀ i, i<3*(BooleanCircuit.signedMultiplier B z).gateCount →
    (base.splice (BooleanCircuit.signedMultiplier B z).chain wiring).1.ramWords[base.ramWords.length+i]?=
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory (D+i.val)=
    ((base.splice (BooleanCircuit.signedMultiplier B z).chain wiring).2
      ((BooleanCircuit.signedMultiplier B z).outputs i)).val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) →
    (i<D ∨ D+B ≤ i) → (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) →
    (i<NT ∨ NT+B ≤ i) → (i<NU ∨ NU+2*B ≤ i) →
    (i<A ∨ A+z.natAbs.bits.length ≤ i) →
    (i<G ∨ G+3*(BooleanCircuit.signedMultiplier B z).gateCount ≤ i) → after.memory i=before.memory i

/-- Metadata reads, the real signed compiler, and the actual output-table copy execute in sequence. -/
theorem machineSteps_neuronTerms_product (pre tail : Program) (o : Oracle) {m N B : ℕ}
    (base : GateChain m N) (wiring : Fin B → Fin N) (s : MachineState)
    (z : ℤ) (E P L D T O NT NU A G cap : ℕ)
    (hlen : pre.length=106) (hp : s.pc=106) (hh : s.halted=false)
    (hE : s.memory 0=E) (hB : s.memory 20=B) (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hP : s.memory (E+44)=P) (hL : s.memory (E+45)=L) (hD : s.memory (E+46)=D)
    (hT : s.memory (E+11)=T) (hO : s.memory (E+12)=O) (hNT : s.memory (E+13)=NT)
    (hNU : s.memory (E+14)=NU) (hA : s.memory (E+19)=A)
    (hsign : s.memory P=(decide (z<0)).toNat) (hmag : s.memory (P+1)=z.natAbs)
    (hEbase : 32 ≤ E) (hPbase : 32 ≤ P) (hPE : P+2 ≤ E) (hEL : E+64 ≤ L)
    (hLD : L+B ≤ D) (hDT : D+B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT)
    (hNTNU : NT+B ≤ NU) (hNUA : NU+2*B ≤ A) (hAG : A+z.natAbs.bits.length ≤ G)
    (hGC : G+3*(BooleanCircuit.signedMultiplier B z).gateCount ≤ cap)
    (hNC : N+(BooleanCircuit.signedMultiplier B z).gateCount ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps
        (pre++neuronTermsProductSetup++relocateProgram 127 signedMultiplierPrefix++
          neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix++tail) o
        (signedMultiplierFuel B z+7*B+28) s=some result ∧
      NeuronTermProductPost s result base wiring z E D T O NT NU A G ∧
      result.elapsed ≤ s.elapsed+3000*wordLength z.natAbs^2+
        200000*(B+1)*(z.natAbs.bits.length+1)*wordLength cap+
        21*signedMultiplierFuel B z+5000*(B+1)*wordLength cap := by
  let c := BooleanCircuit.signedMultiplier B z
  obtain ⟨u,hu,upc,uh,um,ui,ua,uo,uq,uhist,ucost⟩ := machineSteps_neuronLoads pre
    (relocateProgram 127 signedMultiplierPrefix++neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix++tail)
    o s neuronTermsProductPairs 106 cap hlen hp hh (by omega) (by decide)
    (by
      intro pair hp
      have hv := neuronTermsProductPairs_valid pair hp
      simp only [neuronTermsProductPairs,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hE,hP,hL,hT,hO,hNT,hNU,hA] <;> omega)
  have get (pair : ℕ × ℕ) (hp : pair∈neuronTermsProductPairs) : u.memory pair.1=s.memory (E+pair.2) := by
    rw [um,neuronLoadsMemory_get s.memory neuronTermsProductPairs (by omega)
      neuronTermsProductPairs_valid neuronTermsProductPairs_distinct pair hp,hE]
  have untouched (i : ℕ) (hi : i=0 ∨ 32 ≤ i ∨ i=8 ∨ i=12 ∨ i=20) : u.memory i=s.memory i := by
    rw [um,neuronLoadsMemory_outside s.memory neuronTermsProductPairs i (by omega)]
    intro pair hp
    simp only [neuronTermsProductPairs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let sf := {u with pc:=0,elapsed:=0}
  obtain ⟨v,hv,vp,vcost⟩ := machineSteps_signedMultiplier [] o base wiring sf z P L T O NT NU A G cap rfl uh
    ((get (1,44) (by simp [neuronTermsProductPairs])).trans hP)
    ((get (2,13) (by simp [neuronTermsProductPairs])).trans hNT)
    ((get (3,14) (by simp [neuronTermsProductPairs])).trans hNU)
    ((get (19,45) (by simp [neuronTermsProductPairs])).trans hL)
    ((untouched 20 (by simp)).trans hB)
    ((get (23,11) (by simp [neuronTermsProductPairs])).trans hT)
    ((get (31,12) (by simp [neuronTermsProductPairs])).trans hO)
    ((get (30,19) (by simp [neuronTermsProductPairs])).trans hA)
    ((untouched 8 (by simp)).trans hN) ((untouched 12 (by simp)).trans hG)
    ((untouched P (Or.inr (Or.inl hPbase))).trans hsign)
    ((untouched (P+1) (Or.inr (Or.inl (by omega)))).trans hmag)
    hPbase (by omega) (by omega) hTO hONT hNTNU hNUA hAG hGC hNC
    (by intro i; exact (untouched (L+i.val) (Or.inr (Or.inl (by omega)))).trans (hinputs i))
  simp only [List.append_nil] at hv
  let preProduct := pre++neuronTermsProductSetup
  have preProductLength : preProduct.length=127 := by simp [preProduct,hlen,neuronTermsProductSetup_length]
  obtain ⟨ve,hvGlobal,hvReloc⟩ := machineSteps_relocate preProduct signedMultiplierPrefix
    (neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix++tail) 127 preProductLength o
    (signedMultiplierFuel B z) sf v hv u.elapsed
  have he : sf.relocate 127 u.elapsed=u := by
    change {u with pc:=127}=u
    have hu127 : u.pc=127 := by simpa [neuronTermsProductPairs] using upc
    rw [← hu127]
  rw [he] at hvGlobal
  let product := v.relocate 127 ve
  have pm (i : ℕ) (hi : i=0 ∨ 32 ≤ i)
      (ht : i<T ∨ T+B ≤ i) (ho : i<O ∨ O+B ≤ i) (hnt : i<NT ∨ NT+B ≤ i)
      (hnu : i<NU ∨ NU+2*B ≤ i) (ha : i<A ∨ A+z.natAbs.bits.length ≤ i)
      (hg : i<G ∨ G+3*c.gateCount ≤ i) : product.memory i=s.memory i := by
    change v.memory i=s.memory i
    rw [vp.memory_eq i (by omega) hg ht ho hnt hnu ha]
    exact untouched i (by omega)
  have p0 : product.memory 0=E := (pm 0 (by simp) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans hE
  have pD : product.memory (E+46)=D := (pm (E+46) (Or.inr (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans hD
  have ppc : product.pc=680 := by change 127+v.pc=680; rw [vp.pc_eq]
  have pcurrent : product.memory 23=T ∨ product.memory 23=O ∨ product.memory 23=NU+B := by
    change v.memory 23=_ ∨ v.memory 23=_ ∨ v.memory 23=_
    rw [vp.current_pointer_eq]
    split
    · exact Or.inr (Or.inr rfl)
    · rcases multiplierTables_pair z.natAbs.bits.reverse T O with h | h <;> rw [h] <;> simp
  let prepared := neuronTermsCopyPrepareResult product
  have prepRun := machineSteps_neuronTerms_copy_prepare
    (preProduct++relocateProgram 127 signedMultiplierPrefix) (relocateProgram 685 copyWordsPrefix++tail)
    o product (by simp [preProductLength,signedMultiplierPrefix_length]) ppc vp.halted_eq (by omega)
  have prepMem (i : ℕ) (hi4 : i≠4) (hi5 : i≠5) (hi6 : i≠6) (hi16 : i≠16) :
      prepared.memory i=product.memory i := by
    simp [prepared,neuronTermsCopyPrepareResult,MachineState.write,hi4,hi5,hi6,hi16]
  let outputs := fun i : Fin B => ((base.splice c.chain wiring).2 (c.outputs i)).val
  let values := List.ofFn outputs
  have valuesLength : values.length=B := List.length_ofFn
  have valuesBound : ∀ v∈values, v ≤ cap := by
    intro value hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    have hi := ((base.splice c.chain wiring).2 (c.outputs i)).isLt
    exact hi.le.trans hNC
  let cf := {prepared with pc:=0,elapsed:=0}
  obtain ⟨r,hr,rpc,rh,r4,r5,r6,r7,rtable,rm,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_copyWords [] o cf values (product.memory 23) D cap rfl vp.halted_eq
      (by simp [cf,prepared,neuronTermsCopyPrepareResult,MachineState.write,valuesLength]; exact vp.width_eq)
      (by simp [cf,prepared,neuronTermsCopyPrepareResult,MachineState.write])
      (by simp [cf,prepared,neuronTermsCopyPrepareResult,MachineState.write,p0,pD])
      (by omega) (by omega) (by rw [valuesLength]; omega) (by rw [valuesLength]; omega) valuesBound
      (by
        intro i
        have hi : i.val<B := by simpa only [valuesLength] using i.isLt
        change prepared.memory (product.memory 23+i.val)=_
        rw [prepMem _ (by omega) (by omega) (by omega) (by omega)]
        simpa only [values,Fin.getElem_fin,List.getElem_ofFn,outputs,c,product,MachineState.relocate] using vp.outputs_eq ⟨i.val,hi⟩)
      (Or.inl (by omega))
  simp only [List.append_nil,valuesLength] at hr
  let preCopy := preProduct++relocateProgram 127 signedMultiplierPrefix++neuronTermsCopySetup
  have preCopyLength : preCopy.length=685 := by
    simp [preCopy,preProductLength,signedMultiplierPrefix_length,neuronTermsCopySetup_length]
  obtain ⟨re,hrGlobal,hrReloc⟩ := machineSteps_relocate preCopy copyWordsPrefix tail 685 preCopyLength
    o (7*B+2) cf r hr prepared.elapsed
  have hrEntry : cf.relocate 685 prepared.elapsed=prepared := rfl
  rw [hrEntry] at hrGlobal
  let result := r.relocate 685 re
  have rmPrep (i : ℕ) (hi : i=0 ∨ 32 ≤ i ∨ i=8 ∨ i=12 ∨ i=20)
      (hd : i<D ∨ D+B ≤ i) : result.memory i=product.memory i := by
    change r.memory i=product.memory i
    rw [rm i (by omega) (by omega) (by omega) (by omega) (by omega) (by simpa only [valuesLength] using hd)]
    exact prepMem i (by omega) (by omega) (by omega) (by omega)
  refine ⟨result,?_,?_,?_⟩
  · rw [show signedMultiplierFuel B z+7*B+28=21+(signedMultiplierFuel B z+(5+(7*B+2))) by omega]
    change machineSteps (pre++neuronLoadsProgram neuronTermsProductPairs++
      (relocateProgram 127 signedMultiplierPrefix++neuronTermsCopySetup++relocateProgram 685 copyWordsPrefix++tail))
      o 21 s=some u at hu
    rw [← neuronTermsProductSetup_eq] at hu
    simp only [List.append_assoc] at hu ⊢
    simp only [preProduct,preCopy,List.append_assoc] at hvGlobal prepRun hrGlobal
    rw [machineSteps_add,hu,Option.bind_some,machineSteps_add,hvGlobal,Option.bind_some,
      machineSteps_add,prepRun,Option.bind_some]
    exact hrGlobal
  · refine ⟨?_,rh,?_,?_,?_,?_,?_,?_,?_,ri.trans (vp.input_eq.trans ui),
      ra.trans (vp.answer_eq.trans ua),ro.trans (vp.output_eq.trans uo),
      rq.trans (vp.query_eq.trans uq),rhist.trans (vp.history_eq.trans uhist),?_⟩
    · change 685+r.pc=693; rw [rpc]
    · exact (rmPrep 0 (by simp) (Or.inl (by omega))).trans p0
    · exact (rmPrep 20 (by simp) (Or.inl (by omega))).trans vp.width_eq
    · exact (rmPrep 8 (by simp) (Or.inl (by omega))).trans vp.wire_eq
    · exact (rmPrep 12 (by simp) (Or.inl (by omega))).trans vp.pointer_eq
    · simpa only [valuesLength,result,MachineState.relocate] using r6
    · intro i hi
      rw [rmPrep (G+i) (Or.inr (Or.inl (by omega))) (Or.inr (by omega))]
      exact vp.records_eq i hi
    · intro i
      simpa only [values,Fin.getElem_fin,List.getElem_ofFn,outputs,c,result,MachineState.relocate] using rtable ⟨i.val,by simpa only [valuesLength] using i.isLt⟩
    · intro i hi hd ht ho hnt hnu ha hg
      exact (rmPrep i (by omega) hd).trans (pm i hi ht ho hnt hnu ha hg)
  · have hW := wordLength_pos cap
    have hBW := Nat.le_mul_of_pos_right (B+1) hW
    have hBpos : 1 ≤ B+1 := by omega
    have hWscale := Nat.le_mul_of_pos_left (wordLength cap) hBpos
    have hEw := wordLength_mono (show E ≤ cap by omega)
    have hDw := wordLength_mono (show D ≤ cap by omega)
    have hAw := wordLength_mono (show E+46 ≤ cap by omega)
    have hBw := wordLength_mono (show B ≤ cap by omega)
    have hTw := wordLength_mono (show product.memory 23 ≤ cap by omega)
    have hpCost : neuronTermsCopyPrepareCost product ≤ 171*wordLength cap := by
      simp only [neuronTermsCopyPrepareCost,p0,pD]
      change 166+wordLength (v.memory 20)+wordLength (product.memory 23)+wordLength E+
        wordLength (E+46)+wordLength D ≤ _
      rw [vp.width_eq]
      omega
    change u.elapsed ≤ s.elapsed+150*7*wordLength cap at ucost
    change v.elapsed ≤ 0+3000*wordLength z.natAbs^2+
      200000*(B+1)*(z.natAbs.bits.length+1)*wordLength cap at vcost
    change ve+0 ≤ u.elapsed+v.elapsed+signedMultiplierFuel B z*(3*wordLength 127) at hvReloc
    rw [show wordLength 127=7 from rfl] at hvReloc
    change r.elapsed ≤ 0+200*(values.length+1)*wordLength cap at rcost
    rw [valuesLength] at rcost
    change re+0 ≤ ve+neuronTermsCopyPrepareCost product+r.elapsed+(7*B+2)*(3*wordLength 685) at hrReloc
    rw [show wordLength 685=10 from rfl] at hrReloc
    change re ≤ _
    nlinarith only [ucost,vcost,hvReloc,rcost,hrReloc,hpCost,hBW,hWscale,hW]

end Autoformalization.ReLUQuadrature
