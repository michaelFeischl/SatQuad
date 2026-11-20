module

public import Autoformalization.ReLUQuadrature.MachineAffineLayerMemory
public import Autoformalization.ReLUQuadrature.MachineNeuronTermsSource

/-! Actual source neuron terms followed by the source sum and physical affine-output storage. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem affineSumFuel_le (count B : ℕ) (hc : 0<count) (hB : 0<B) :
    sumWordsMachineFuel count B+7*B+5 ≤ 300*count*B := by
  rw [sumWordsMachineFuel,ite_eq_right (Nat.ne_of_gt hB)]
  have hcB := Nat.le_mul_of_pos_right count hB
  have hBc := Nat.le_mul_of_pos_left B hc
  have hp := Nat.mul_pos hc hB
  nlinarith only [hcB,hBc,hp]

/-- Exact data after real term generation, actual sum preparation and the real sum-to-buffer call. -/
structure AffineNeuronPost {p n m : ℕ+} {a N B : ℕ} (before after : MachineState)
    (layer : Layer p n m) (row : Fin (m : ℕ)) (base : GateChain a N)
    (wiring : Fin ((n : ℕ)*B) → Fin N) (E P D Q C G q : ℕ) : Prop where
  pc_eq : after.pc=1101
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+(layer.neuronCircuit q B row).gateCount
  gate_pointer_eq : after.memory 12=G+3*(layer.neuronCircuit q B row).gateCount
  weight_saved_eq : after.memory (E+38)=P+2*(n : ℕ)
  destination_end_eq : after.memory 6=D+B
  records_eq : ∀ i, i<3*(layer.neuronCircuit q B row).gateCount →
    (base.splice (layer.neuronCircuit q B row).chain wiring).1.ramWords[base.ramWords.length+i]?=
      some (after.memory (G+i))
  outputs_eq : ∀ j : Fin B, after.memory (D+j.val)=
    ((base.splice (layer.neuronCircuit q B row).chain wiring).2 ((layer.neuronCircuit q B row).outputs j)).val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) → i ≠ E+38 → (i<E+40 ∨ E+51 ≤ i) →
    (i<D ∨ D+B ≤ i) → (i<Q ∨ C ≤ i) →
    (i<G ∨ G+3*(layer.neuronCircuit q B row).gateCount ≤ i) → after.memory i=before.memory i

/-- Real source terms followed by the real source sum, with the resulting word physically stored. -/
theorem machineSteps_affineLayer_emitNeuron (tail : Program) (o : Oracle)
    {p n m : ℕ+} {a N B : ℕ} (layer : Layer p n m) (row : Fin (m : ℕ))
    (base : GateChain a N) (wiring : Fin ((n : ℕ)*B) → Fin N) (s : MachineState)
    (E P BP q L D Q T O NT NU SA SB A C G cap : ℕ)
    (hp : s.pc=76) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h10 : s.memory 10=(n : ℕ)) (h13 : s.memory 13=P) (h14 : s.memory 14=BP)
    (h17 : s.memory 17=q) (h19 : s.memory 19=L) (h20 : s.memory 20=B)
    (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hzero : ∀ i : Fin 3, s.memory (i.val+1)=0)
    (hQ : s.memory (E+10)=Q) (hT : s.memory (E+11)=T) (hO : s.memory (E+12)=O)
    (hNT : s.memory (E+13)=NT) (hNU : s.memory (E+14)=NU)
    (hSA : s.memory (E+17)=SA) (hSB : s.memory (E+18)=SB) (hA : s.memory (E+19)=A)
    (hn : s.memory (E+33)=(n : ℕ)) (hD : s.memory (E+36)=D)
    (hbsign : s.memory BP=(decide ((layer.bias row).val<0)).toNat)
    (hbmag : s.memory (BP+1)=(layer.bias row).val.natAbs)
    (hsign : ∀ i : Fin (n : ℕ), s.memory (P+2*i.val)=(decide ((layer.weight row i).val<0)).toNat)
    (hmag : ∀ i : Fin (n : ℕ), s.memory (P+2*i.val+1)=(layer.weight row i).val.natAbs)
    (hE : 32 ≤ E) (hP : 32 ≤ P) (hBP : 32 ≤ BP) (hPE : P+2*(n : ℕ) ≤ E) (hBPE : BP+2 ≤ E)
    (hEL : E+64 ≤ L) (hLD : L+(n : ℕ)*B ≤ D) (hDQ : D+B ≤ Q)
    (hQT : Q+((n : ℕ)+1)*B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT) (hNTNU : NT+B ≤ NU)
    (hNUSA : NU+2*B ≤ SA) (hSASB : SA+B ≤ SB) (hSBA : SB+B ≤ A)
    (hAC : A+((p : ℕ)+1) ≤ C) (hCG : C ≤ G) (hqB : q ≤ B) (hpB : (p : ℕ) ≤ B)
    (hGC : G+3*(layer.neuronCircuit q B row).gateCount ≤ cap)
    (hNC : N+(layer.neuronCircuit q B row).gateCount ≤ cap)
    (hinputs : ∀ i : Fin ((n : ℕ)*B), s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (affineLayerPrefix++tail) o
        (neuronTermsFuel B q (fun i => (layer.weight row i).val)+20+
          (sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5)) s=some result ∧
      AffineNeuronPost s result layer row base wiring E P D Q C G q ∧
      result.elapsed ≤ s.elapsed+6000000*((n : ℕ)+1)*(B*(p : ℕ))*wordLength cap := by
  let terms := BooleanCircuit.batch ((n : ℕ)*B) B ((n : ℕ)+1) (layer.neuronTerms q B row)
  let sum := BooleanCircuit.sumWords ((n : ℕ)+1) B
  have gateEq : (layer.neuronCircuit q B row).gateCount=terms.gateCount+sum.gateCount :=
    BooleanCircuit.compose_gateCount sum terms
  have hB : 0<B := lt_of_lt_of_le p.pos hpB
  have hGcap : G ≤ cap := by omega
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨t,ht,tp,tfuel,tcost⟩ := machineSteps_neuronTerms_source [] o layer row base wiring localFrame
    E P BP q L Q T O NT NU A G cap rfl hh h0 h10 h13 h14 h17 h19 h20 h8 h12
    hQ hT hO hNT hNU hA
    (by
      intro i
      by_cases hi : i.val=0
      · change s.memory i.val ≤ cap; rw [hi,h0]; omega
      · have hiz := hzero ⟨i.val-1,by have := i.isLt; omega⟩
        change s.memory i.val ≤ cap
        rw [show i.val=(i.val-1)+1 by omega,hiz]; omega)
    hbsign hbmag hsign hmag hE hP hBP hPE hBPE hEL (by omega) hQT hTO hONT hNTNU
    (by omega) (by omega) hqB hpB (by omega)
    (by change G+3*terms.gateCount ≤ cap; rw [gateEq] at hGC; omega)
    (by change N+terms.gateCount ≤ cap; rw [gateEq] at hNC; omega)
    (by intro i j; simpa only [BooleanCircuit.wordWire_val,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm]
          using hinputs (BooleanCircuit.wordWire i j))
  simp only [List.append_nil] at ht
  obtain ⟨te,hterms,termCost⟩ := machineSteps_relocate affineLayerBeforeTerms neuronTermsPrefix
    (affineLayerSaveWeight++affineLayerSumSetup++relocateProgram 840 sumStorePrefix++
      affineLayerFooter++affineLayerRestore++tail) 76 affineLayerBeforeTerms_length o
    (neuronTermsFuel B q (fun i => (layer.weight row i).val)) localFrame t ht s.elapsed
  have entry : localFrame.relocate 76 s.elapsed=s := by change {s with pc:=76}=s; rw [← hp]
  rw [entry] at hterms
  let actual := t.relocate 76 te
  have tpc : actual.pc=820 := by change 76+t.pc=820; rw [tp.pc_eq]
  have t0 : actual.memory 0=E := tp.base_eq
  have t13 : actual.memory 13=P+2*(n : ℕ) := tp.parameter_port_eq
  have twire : actual.memory 8=N+terms.gateCount := by
    have g := layer.neuronTerms_batch_gateCount_eq q B row
    change terms.gateCount=2+neuronWeightsGateCount B (fun i => (layer.weight row i).val) at g
    have h:=tp.wire_eq; change actual.memory 8=_ at h; omega
  have tgate : actual.memory 12=G+3*terms.gateCount := by
    have g := layer.neuronTerms_batch_gateCount_eq q B row
    change terms.gateCount=2+neuronWeightsGateCount B (fun i => (layer.weight row i).val) at g
    have h:=tp.gate_pointer_eq; change actual.memory 12=_ at h; omega
  have tkeep (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i<E+40 ∨ E+51 ≤ i)
      (hw : i<Q ∨ C ≤ i) (hg : i<G ∨ G+3*terms.gateCount ≤ i) : actual.memory i=s.memory i := by
    have g := layer.neuronTerms_batch_gateCount_eq q B row
    change terms.gateCount=2+neuronWeightsGateCount B (fun i => (layer.weight row i).val) at g
    exact tp.memory_eq i hi hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨we,hweight,wcost⟩ := machineSteps_neuronStoreMetadata_at affineLayerBeforeWeightSave
    (affineLayerSumSetup++relocateProgram 840 sumStorePrefix++affineLayerFooter++affineLayerRestore++tail)
    o actual 820 13 38 affineLayerBeforeWeightSave_length tpc tp.halted_eq (by decide)
  let saved := {neuronStoreMetadataResult actual 13 38 with pc:=823,elapsed:=we}
  have saveKeep (i : ℕ) (h16 : i ≠ 16) (h38 : i ≠ E+38) : saved.memory i=actual.memory i := by
    simp only [saved,neuronStoreMetadataResult,MachineState.write,t0,h16,h38,↓reduceIte]
  have save0 : saved.memory 0=E := (saveKeep 0 (by omega) (by omega)).trans t0
  have weightCell : saved.memory (E+38)=P+2*(n : ℕ) := by
    simp only [saved,neuronStoreMetadataResult,MachineState.write,t0,↓reduceIte,t13]
  have keptMeta (off : ℕ) (hoff : off<38) : saved.memory (E+off)=s.memory (E+off) := by
    rw [saveKeep _ (by omega) (by omega)]
    exact tkeep _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨prepared,hprepare,ppc,phh,pm,p18,pports,pi,pa,po,pq,phist,pcost⟩ :=
    machineSteps_affineLayer_sumSetup affineLayerBeforeSumSetup
      (relocateProgram 840 sumStorePrefix++affineLayerFooter++affineLayerRestore++tail)
      o saved cap affineLayerBeforeSumSetup_length rfl tp.halted_eq (by rw [save0]; exact hE)
      (by rw [save0]; omega) (by rw [save0,keptMeta 33 (by decide),hn]; omega)
      (by
        intro pair hp
        simp only [affineLayerSumLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl
        all_goals rw [save0,keptMeta _ (by decide)]
        · rw [hQ]; omega
        · rw [hSA]; omega
        · rw [hSB]; omega
        · rw [hD]; omega)
  have prepKeep (i : ℕ) (h3 : i ≠ 3) (h16 : i ≠ 16) (h18 : i ≠ 18) (h19 : i ≠ 19)
      (h22 : i ≠ 22) (h23 : i ≠ 23) (h31 : i ≠ 31) : prepared.memory i=saved.memory i := by
    rw [pm,neuronLoadsMemory_outside _ _ _ h16 (by
      intro pair hp
      simp only [affineLayerSumLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption)]
    simp only [affineLayerSumIncrementResult,neuronLoadMetadataResult,MachineState.write,h18,h22,h16,↓reduceIte]
  have prepHigh (i : ℕ) (hi : 32 ≤ i) : prepared.memory i=saved.memory i :=
    prepKeep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have prep0 : prepared.memory 0=E := (prepKeep 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans save0
  have prepB : prepared.memory 20=B := by
    rw [prepKeep 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      saveKeep 20 (by decide) (by omega)]
    exact tp.width_eq
  have prepN : prepared.memory 8=N+terms.gateCount := by
    rw [prepKeep 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      saveKeep 8 (by decide) (by omega)]
    exact twire
  have prepG : prepared.memory 12=G+3*terms.gateCount := by
    rw [prepKeep 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      saveKeep 12 (by decide) (by omega)]
    exact tgate
  have prepCount : prepared.memory 18=(n : ℕ)+1 := by rw [p18,save0,keptMeta 33 (by decide),hn]
  have port (pair : ℕ × ℕ) (hp : pair∈affineLayerSumLoads) :
      prepared.memory pair.1=s.memory (E+pair.2) := by
    rw [pports pair hp,save0,keptMeta _ ?_]
    simp only [affineLayerSumLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  have prepQ : prepared.memory 19=Q := (port (19,10) (by simp [affineLayerSumLoads])).trans hQ
  have prepSA : prepared.memory 23=SA := (port (23,17) (by simp [affineLayerSumLoads])).trans hSA
  have prepSB : prepared.memory 31=SB := (port (31,18) (by simp [affineLayerSumLoads])).trans hSB
  have prepD : prepared.memory 3=D := (port (3,36) (by simp [affineLayerSumLoads])).trans hD
  let termBase := (base.splice terms.chain wiring).1
  let termWire := fun i => (base.splice terms.chain wiring).2 (terms.outputs i)
  have sumInputs (i : Fin (((n : ℕ)+1)*B)) : prepared.memory (Q+i.val)=(termWire i).val := by
    rw [prepHigh _ (by omega),saveKeep _ (by omega) (by omega)]
    obtain ⟨⟨j,b⟩,rfl⟩ := (finProdFinEquiv : Fin ((n : ℕ)+1) × Fin B ≃ Fin (((n : ℕ)+1)*B)).surjective i
    have h := tp.source_outputs_eq j b
    change actual.memory (Q+j.val*B+b.val)=(termWire (BooleanCircuit.wordWire j b)).val at h
    change actual.memory (Q+(BooleanCircuit.wordWire j b).val)=(termWire (BooleanCircuit.wordWire j b)).val
    rw [BooleanCircuit.wordWire_val]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using h
  let sumFrame := {prepared with pc:=0,elapsed:=0}
  obtain ⟨u,hu,up,ucost⟩ := machineSteps_sumStore [] o termBase ((n : ℕ)+1) B termWire sumFrame
    Q SA SB (G+3*terms.gateCount) D cap rfl phh prepCount prepQ prepB prepSA prepSB prepN prepG prepD
    (by omega) (by omega) (by omega) (by omega) hDQ (by omega) (by omega)
    (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr hSASB)
    (by change G+3*terms.gateCount+3*sum.gateCount ≤ cap; rw [gateEq] at hGC; omega)
    (by change N+terms.gateCount+sum.gateCount ≤ cap; rw [gateEq] at hNC; omega) sumInputs
  simp only [List.append_nil] at hu
  obtain ⟨elapsed,hsum,sumCost⟩ := machineSteps_relocate affineLayerBeforeSum sumStorePrefix
    (affineLayerFooter++affineLayerRestore++tail) 840 affineLayerBeforeSum_length o
    (sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5) sumFrame u hu prepared.elapsed
  have sumEntry : sumFrame.relocate 840 prepared.elapsed=prepared := by
    change {prepared with pc:=840}=prepared; rw [← ppc]
  rw [sumEntry] at hsum
  let result := u.relocate 840 elapsed
  have afterTerms (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i ≠ E+38)
      (hd : i<D ∨ D+B ≤ i) (ha : i<SA ∨ SA+B ≤ i) (hb : i<SB ∨ SB+B ≤ i)
      (hg : i<G+3*terms.gateCount ∨ G+3*terms.gateCount+3*sum.gateCount ≤ i) :
      result.memory i=actual.memory i := by
    have low : i ≠ 3 ∧ i ≠ 16 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 31 := by omega
    have hs : i∉sumWordsScratch := by
      rcases hi with rfl|hi
      · decide
      · exact not_mem_sumWordsScratch i hi
    change u.memory i=_
    rw [up.memory_eq i hs hg ha hb hd,prepKeep i low.1 low.2.1 low.2.2.1 low.2.2.2.1
      low.2.2.2.2.1 low.2.2.2.2.2.1 low.2.2.2.2.2.2,saveKeep i low.2.1 hm]
  have fullFrame (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm38 : i ≠ E+38) (hm : i<E+40 ∨ E+51 ≤ i)
      (hd : i<D ∨ D+B ≤ i) (hw : i<Q ∨ C ≤ i)
      (hg : i<G ∨ G+3*(layer.neuronCircuit q B row).gateCount ≤ i) : result.memory i=s.memory i := by
    rw [gateEq] at hg
    rw [afterTerms i hi hm38 hd (by omega) (by omega) (by omega)]
    exact tkeep i hi hm hw (by omega)
  have sumRam : (termBase.splice sum.chain termWire).1.ramWords=termBase.ramWords++
      (sum.chain.spliceRecords (N+terms.gateCount) (fun j => (termWire j).val)).flatMap GateRecord.words := by
    rw [GateChain.ramWords,GateChain.splice_records,List.flatMap_append]
    rfl
  have neuronRam : (base.splice (layer.neuronCircuit q B row).chain wiring).1.ramWords=
      (termBase.splice sum.chain termWire).1.ramWords := by
    rw [GateChain.splice_neuronCircuit_ramWords,sumRam]
  have termLength : termBase.ramWords.length=base.ramWords.length+3*terms.gateCount :=
    GateChain.splice_circuit_ramWords_length base terms wiring
  refine ⟨result,?_,?_,?_⟩
  · have ht' : machineSteps (affineLayerPrefix++tail) o
        (neuronTermsFuel B q (fun i => (layer.weight row i).val)) s=some actual := by
      simpa only [affineLayerPrefix,affineLayerBeforeRestore,affineLayerBeforeFooter,affineLayerBeforeSum,
        affineLayerBeforeSumSetup,affineLayerBeforeWeightSave,List.append_assoc] using hterms
    have hw' : machineSteps (affineLayerPrefix++tail) o 3 actual=some saved := by
      simpa only [affineLayerPrefix,affineLayerBeforeRestore,affineLayerBeforeFooter,affineLayerBeforeSum,
        affineLayerBeforeSumSetup,affineLayerSaveWeight,List.append_assoc] using hweight
    have hp' : machineSteps (affineLayerPrefix++tail) o 17 saved=some prepared := by
      simpa only [affineLayerPrefix,affineLayerBeforeRestore,affineLayerBeforeFooter,affineLayerBeforeSum,List.append_assoc] using hprepare
    have hs' : machineSteps (affineLayerPrefix++tail) o
        (sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5) prepared=some result := by
      simpa only [affineLayerPrefix,affineLayerBeforeRestore,affineLayerBeforeFooter,List.append_assoc] using hsum
    rw [show neuronTermsFuel B q (fun i => (layer.weight row i).val)+20+
      (sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5)=
      neuronTermsFuel B q (fun i => (layer.weight row i).val)+(3+(17+
        (sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5))) by omega,
      machineSteps_add,ht',Option.bind_some,machineSteps_add,hw',Option.bind_some,
      machineSteps_add,hp',Option.bind_some]
    exact hs'
  · refine ⟨?_,up.halted_eq,?_,?_,?_,?_,?_,up.destination_end_eq,?_,?_,
      up.input_eq.trans (pi.trans tp.input_eq),up.answer_eq.trans (pa.trans tp.answer_eq),
      up.output_eq.trans (po.trans tp.output_eq),up.query_eq.trans (pq.trans tp.query_eq),
      up.history_eq.trans (phist.trans tp.history_eq),fullFrame⟩
    · change 840+u.pc=1101; rw [up.pc_eq]
    · exact (up.headers_eq ⟨0,by decide⟩).trans prep0
    · exact (up.metadata_eq 20 (by simp)).trans prepB
    · change u.memory 8=N+_
      rw [up.wire_eq,gateEq,Nat.add_assoc]
      rfl
    · change u.memory 12=G+_
      rw [up.gate_pointer_eq,gateEq,Nat.mul_add,Nat.add_assoc]
    · change u.memory (E+38)=_
      rw [up.memory_eq _ (not_mem_sumWordsScratch _ (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),prepHigh _ (by omega)]
      exact weightCell
    · intro i hi
      by_cases hit : i<3*terms.gateCount
      · rw [neuronRam,sumRam,List.getElem?_append_left (by omega)]
        rw [afterTerms _ (Or.inr (by omega)) (by omega) (Or.inr (by omega))
          (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))]
        exact tp.source_records_eq i hit
      · have his : i-3*terms.gateCount<3*sum.gateCount := by rw [gateEq] at hi; omega
        have hr := up.records_eq (i-3*terms.gateCount) his
        rw [neuronRam,show base.ramWords.length+i=termBase.ramWords.length+(i-3*terms.gateCount) by omega]
        simpa only [sum,result,MachineState.relocate,show G+3*terms.gateCount+(i-3*terms.gateCount)=G+i by omega] using hr
    · intro j
      rw [GateChain.splice_neuronCircuit_output]
      exact up.outputs_eq j
  · let K := ((n : ℕ)+1)*(B*(p : ℕ))
    have hKW : K ≤ K*wordLength cap := Nat.le_mul_of_pos_right K (wordLength_pos cap)
    have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hB p.pos))
    have tf : neuronTermsFuel B q (fun i => (layer.weight row i).val) ≤ 4500*K := by
      simpa only [K,Nat.mul_assoc] using tfuel
    have sf : sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5 ≤ 300*K := by
      apply (affineSumFuel_le ((n : ℕ)+1) B (Nat.succ_pos _) hB).trans
      have hb := Nat.le_mul_of_pos_right B p.pos
      simpa only [K,Nat.mul_assoc] using Nat.mul_le_mul_left (300*((n : ℕ)+1)) hb
    have factors : ((n : ℕ)+2)*(B+1) ≤ 4*K := by
      have h1 := Nat.mul_le_mul (show (n : ℕ)+2 ≤ 2*((n : ℕ)+1) by omega) (show B+1 ≤ 2*B by omega)
      have h2 := Nat.mul_le_mul_left (4*((n : ℕ)+1)) (Nat.le_mul_of_pos_right B p.pos)
      dsimp only [K]
      nlinarith only [h1,h2]
    have sumBound := Nat.mul_le_mul_left (500000*wordLength cap) factors
    have weightBound := neuronStoreMetadataCost_le actual 13 38 cap (by omega)
      (by rw [t0]; omega) (by rw [t13]; omega)
    change t.elapsed ≤ 0+3000000*((n : ℕ)+1)*(B*(p : ℕ))*wordLength cap at tcost
    change te+0 ≤ s.elapsed+t.elapsed+neuronTermsFuel B q (fun i => (layer.weight row i).val)*(3*wordLength 76) at termCost
    change we ≤ te+neuronStoreMetadataCost actual 13 38+9*wordLength 820 at wcost
    change prepared.elapsed ≤ we+1500*wordLength cap at pcost
    change u.elapsed ≤ 0+500000*((n : ℕ)+1+1)*(B+1)*wordLength cap at ucost
    change elapsed+0 ≤ prepared.elapsed+u.elapsed+(sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5)*(3*wordLength 840) at sumCost
    rw [show wordLength 76=7 from rfl] at termCost
    rw [show wordLength 820=10 from rfl] at wcost
    rw [show wordLength 840=10 from rfl] at sumCost
    change elapsed ≤ _
    have w := wordLength_pos cap
    have hScale := Nat.mul_le_mul_right (wordLength cap) hK
    dsimp only [K] at tf sf hKW hK factors sumBound hScale
    nlinarith only [tcost,termCost,wcost,pcost,ucost,sumCost,weightBound,tf,sf,hKW,hK,sumBound,hScale,w]

def affineRowFuel {p n m : ℕ+} (layer : Layer p n m) (row : Fin (m : ℕ)) (q B : ℕ) : ℕ :=
  neuronTermsFuel B q (fun i => (layer.weight row i).val)+20+
    (sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5)+42

theorem affineRowFuel_le {p n m : ℕ+} (layer : Layer p n m) (row : Fin (m : ℕ))
    (q B : ℕ) (hpB : (p : ℕ) ≤ B) : affineRowFuel layer row q B ≤ 6000*((n : ℕ)+1)*(B*(p : ℕ)) := by
  have hB : 0<B := lt_of_lt_of_le p.pos hpB
  have ht := neuronTermsFuel_le (layer.weight row) B q hpB
  have hs := affineSumFuel_le ((n : ℕ)+1) B (Nat.succ_pos _) hB
  have hb := Nat.le_mul_of_pos_right B p.pos
  have hk := Nat.mul_le_mul_left ((n : ℕ)+1) hb
  have hpos := Nat.mul_pos (Nat.succ_pos (n : ℕ)) (Nat.mul_pos hB p.pos)
  unfold affineRowFuel
  nlinarith only [ht,hs,hk,hpos]

structure AffineRowPost {p n m : ℕ+} {a N B : ℕ} (before after : MachineState)
    (layer : Layer p n m) (row : Fin (m : ℕ)) (base : GateChain a N)
    (wiring : Fin ((n : ℕ)*B) → Fin N) (E P BP q L D Q C G remaining : ℕ) : Prop where
  pc_eq : after.pc=54
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+(layer.neuronCircuit q B row).gateCount
  gate_pointer_eq : after.memory 12=G+3*(layer.neuronCircuit q B row).gateCount
  weight_eq : after.memory (E+38)=P+2*(n : ℕ)
  bias_eq : after.memory (E+37)=BP+2
  destination_eq : after.memory (E+36)=D+B
  remaining_eq : after.memory (E+39)=remaining-1
  records_eq : ∀ i, i<3*(layer.neuronCircuit q B row).gateCount →
    (base.splice (layer.neuronCircuit q B row).chain wiring).1.ramWords[base.ramWords.length+i]?=
      some (after.memory (G+i))
  outputs_eq : ∀ j : Fin B, after.memory (D+j.val)=
    ((base.splice (layer.neuronCircuit q B row).chain wiring).2 ((layer.neuronCircuit q B row).outputs j)).val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) → (i<E+36 ∨ E+51 ≤ i) →
    (i<D ∨ D+B ≤ i) → (i<Q ∨ C ≤ i) →
    (i<G ∨ G+3*(layer.neuronCircuit q B row).gateCount ≤ i) → after.memory i=before.memory i

/-- One positive-count iteration performs every actual call and every persistent cursor update. -/
theorem machineSteps_affineLayer_row (tail : Program) (o : Oracle)
    {p n m : ℕ+} {a N B : ℕ} (layer : Layer p n m) (row : Fin (m : ℕ))
    (base : GateChain a N) (wiring : Fin ((n : ℕ)*B) → Fin N) (s : MachineState)
    (E P BP q L D Q T O NT NU SA SB A C G remaining cap : ℕ)
    (hp : s.pc=54) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h20 : s.memory 20=B) (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hL : s.memory (E+8)=L) (hQ : s.memory (E+10)=Q) (hT : s.memory (E+11)=T)
    (hO : s.memory (E+12)=O) (hNT : s.memory (E+13)=NT) (hNU : s.memory (E+14)=NU)
    (hSA : s.memory (E+17)=SA) (hSB : s.memory (E+18)=SB) (hA : s.memory (E+19)=A)
    (hn : s.memory (E+33)=(n : ℕ)) (hD : s.memory (E+36)=D)
    (hBPmeta : s.memory (E+37)=BP) (hPmeta : s.memory (E+38)=P)
    (hcount : s.memory (E+39)=remaining) (hq : s.memory (E+51)=q)
    (hremaining : 0<remaining) (hrC : remaining ≤ cap)
    (hbsign : s.memory BP=(decide ((layer.bias row).val<0)).toNat)
    (hbmag : s.memory (BP+1)=(layer.bias row).val.natAbs)
    (hsign : ∀ i : Fin (n : ℕ), s.memory (P+2*i.val)=(decide ((layer.weight row i).val<0)).toNat)
    (hmag : ∀ i : Fin (n : ℕ), s.memory (P+2*i.val+1)=(layer.weight row i).val.natAbs)
    (hE : 32 ≤ E) (hP : 32 ≤ P) (hBP : 32 ≤ BP) (hPE : P+2*(n : ℕ) ≤ E) (hBPE : BP+2 ≤ E)
    (hEL : E+64 ≤ L) (hLD : L+(n : ℕ)*B ≤ D) (hDQ : D+B ≤ Q)
    (hQT : Q+((n : ℕ)+1)*B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT) (hNTNU : NT+B ≤ NU)
    (hNUSA : NU+2*B ≤ SA) (hSASB : SA+B ≤ SB) (hSBA : SB+B ≤ A)
    (hAC : A+((p : ℕ)+1) ≤ C) (hCG : C ≤ G) (hqB : q ≤ B) (hpB : (p : ℕ) ≤ B)
    (hGC : G+3*(layer.neuronCircuit q B row).gateCount ≤ cap)
    (hNC : N+(layer.neuronCircuit q B row).gateCount ≤ cap)
    (hinputs : ∀ i : Fin ((n : ℕ)*B), s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (affineLayerPrefix++tail) o (affineRowFuel layer row q B) s=some result ∧
      AffineRowPost s result layer row base wiring E P BP q L D Q C G remaining ∧
      result.elapsed ≤ s.elapsed+7000000*((n : ℕ)+1)*(B*(p : ℕ))*wordLength cap := by
  have hGcap : G ≤ cap := by omega
  let tested := affineLayerTestResult s
  have tm (i : ℕ) (h13 : i≠13) (h16 : i≠16) : tested.memory i=s.memory i := by
    simp only [tested,affineLayerTestResult,MachineState.write,h13,h16,↓reduceIte]
  have t0 : tested.memory 0=E := (tm 0 (by decide) (by decide)).trans h0
  have tpc : tested.pc=58 := by simp [tested,affineLayerTestResult,h0,hcount,Nat.ne_of_gt hremaining]
  have ht := machineSteps_affineLayer_test affineLayerBeforeLoop
    (affineLayerLoopBody++affineLayerRestore++tail) o s affineLayerBeforeLoop_length hp hh (by omega)
  obtain ⟨ready,hready,rpc,rhh,rm,ri,ra,ro,rq,rhist,rcost⟩ := machineSteps_affineLayer_termSetup
    affineLayerBeforeTermSetup
    (relocateProgram 76 neuronTermsPrefix++affineLayerSaveWeight++affineLayerSumSetup++
      relocateProgram 840 sumStorePrefix++affineLayerFooter++affineLayerRestore++tail)
    o tested cap affineLayerBeforeTermSetup_length tpc hh (by rw [t0]; exact hE)
    (by
      intro pair hp
      simp only [affineLayerTermLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl
      all_goals rw [t0,tm _ (by omega) (by omega)]
      · rw [hn]; omega
      · rw [hPmeta]; omega
      · rw [hBPmeta]; omega
      · rw [hq]; omega
      · rw [hL]; omega)
  have readyKeep (i : ℕ) (hi : i=0 ∨ 32 ≤ i ∨ i=8 ∨ i=12 ∨ i=20) : ready.memory i=s.memory i := by
    rw [rm]
    simp only [show i≠3 by omega,show i≠2 by omega,show i≠1 by omega,↓reduceIte]
    rw [neuronLoadsMemory_outside _ _ _ (by omega) (by
      intro pair hp
      simp only [affineLayerTermLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> omega),tm i (by omega) (by omega)]
  have port (pair : ℕ × ℕ) (hp : pair∈affineLayerTermLoads) :
      ready.memory pair.1=s.memory (E+pair.2) := by
    have hlo : 10 ≤ pair.1 := by
      simp only [affineLayerTermLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [rm]
    simp only [show pair.1≠3 by omega,show pair.1≠2 by omega,show pair.1≠1 by omega,↓reduceIte]
    rw [neuronLoadsMemory_get _ _ (by rw [t0]; exact hE) affineLayerTermLoads_valid
      affineLayerTermLoads_distinct pair hp,t0,tm _ (by omega) (by omega)]
  have readyMeta (off : ℕ) : ready.memory (E+off)=s.memory (E+off) := readyKeep _ (Or.inr (Or.inl (by omega)))
  obtain ⟨emitted,he,ep,ecost⟩ := machineSteps_affineLayer_emitNeuron tail o layer row base wiring ready
    E P BP q L D Q T O NT NU SA SB A C G cap rpc rhh
    ((readyKeep 0 (Or.inl rfl)).trans h0)
    ((port (10,33) (by simp [affineLayerTermLoads])).trans hn)
    ((port (13,38) (by simp [affineLayerTermLoads])).trans hPmeta)
    ((port (14,37) (by simp [affineLayerTermLoads])).trans hBPmeta)
    ((port (17,51) (by simp [affineLayerTermLoads])).trans hq)
    ((port (19,8) (by simp [affineLayerTermLoads])).trans hL)
    ((readyKeep 20 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans h20)
    ((readyKeep 8 (Or.inr (Or.inr (Or.inl rfl)))).trans h8)
    ((readyKeep 12 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans h12)
    (by intro i; rw [rm]; have hi:=i.isLt
        have hs : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
        rcases hs with h|h|h <;> simp [h])
    ((readyMeta 10).trans hQ) ((readyMeta 11).trans hT) ((readyMeta 12).trans hO)
    ((readyMeta 13).trans hNT) ((readyMeta 14).trans hNU) ((readyMeta 17).trans hSA)
    ((readyMeta 18).trans hSB) ((readyMeta 19).trans hA) ((readyMeta 33).trans hn) ((readyMeta 36).trans hD)
    ((readyKeep BP (Or.inr (Or.inl hBP))).trans hbsign)
    ((readyKeep (BP+1) (Or.inr (Or.inl (by omega)))).trans hbmag)
    (fun i => (readyKeep _ (Or.inr (Or.inl (by omega)))).trans (hsign i))
    (fun i => (readyKeep _ (Or.inr (Or.inl (by omega)))).trans (hmag i))
    hE hP hBP hPE hBPE hEL hLD hDQ hQT hTO hONT hNTNU hNUSA hSASB hSBA hAC hCG hqB hpB hGC hNC
    (fun i => (readyKeep _ (Or.inr (Or.inl (by omega)))).trans (hinputs i))
  have emeta (off : ℕ) (hoff : off<38 ∨ off=39) : emitted.memory (E+off)=s.memory (E+off) := by
    rw [ep.memory_eq _ (Or.inr (by omega)) (by omega) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact readyMeta off
  have ebias : emitted.memory (E+37)=BP := (emeta 37 (Or.inl (by decide))).trans hBPmeta
  have ecount : emitted.memory (E+39)=remaining := (emeta 39 (Or.inr rfl)).trans hcount
  let result := affineLayerFooterResult emitted
  have footer := machineSteps_affineLayer_footer affineLayerBeforeFooter (affineLayerRestore++tail)
    o emitted affineLayerBeforeFooter_length ep.pc_eq ep.halted_eq (by rw [ep.base_eq]; exact hE)
  have fk (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (h36 : i≠E+36) (h37 : i≠E+37) (h39 : i≠E+39) :
      result.memory i=emitted.memory i :=
    affineLayerFooterResult_memory emitted i (by omega) (by omega) (by omega)
      (by rw [ep.base_eq]; exact h36) (by rw [ep.base_eq]; exact h37) (by rw [ep.base_eq]; exact h39)
  refine ⟨result,?_,?_,?_⟩
  · have ht' : machineSteps (affineLayerPrefix++tail) o 4 s=some tested := by
      simpa only [affineLayerPrefix_phases,List.append_assoc] using ht
    have hr' : machineSteps (affineLayerPrefix++tail) o 18 tested=some ready := by
      simpa only [affineLayerPrefix,affineLayerBeforeRestore,affineLayerBeforeFooter,affineLayerBeforeSum,
        affineLayerBeforeSumSetup,affineLayerBeforeWeightSave,affineLayerBeforeTerms,List.append_assoc] using hready
    have hf' : machineSteps (affineLayerPrefix++tail) o 20 emitted=some result := by
      simpa only [affineLayerPrefix,affineLayerBeforeRestore,List.append_assoc] using footer
    rw [show affineRowFuel layer row q B=4+(18+((neuronTermsFuel B q (fun i => (layer.weight row i).val)+20+
      (sumWordsMachineFuel ((n : ℕ)+1) B+7*B+5))+20)) by unfold affineRowFuel; omega,
      machineSteps_add,ht',Option.bind_some,machineSteps_add,hr',Option.bind_some,
      machineSteps_add,he,Option.bind_some]
    exact hf'
  · refine ⟨rfl,ep.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      ep.input_eq.trans ri,ep.answer_eq.trans ra,ep.output_eq.trans ro,
      ep.query_eq.trans rq,ep.history_eq.trans rhist,?_⟩
    · exact (fk 0 (Or.inl rfl) (by omega) (by omega) (by omega)).trans ep.base_eq
    · change (affineLayerFooterResult emitted).memory 20=B
      rw [affineLayerFooterResult_memory _ _ (by decide) (by decide) (by decide)
        (by rw [ep.base_eq]; omega) (by rw [ep.base_eq]; omega) (by rw [ep.base_eq]; omega)]
      exact ep.width_eq
    · change (affineLayerFooterResult emitted).memory 8=_
      rw [affineLayerFooterResult_memory _ _ (by decide) (by decide) (by decide)
        (by rw [ep.base_eq]; omega) (by rw [ep.base_eq]; omega) (by rw [ep.base_eq]; omega)]
      exact ep.wire_eq
    · change (affineLayerFooterResult emitted).memory 12=_
      rw [affineLayerFooterResult_memory _ _ (by decide) (by decide) (by decide)
        (by rw [ep.base_eq]; omega) (by rw [ep.base_eq]; omega) (by rw [ep.base_eq]; omega)]
      exact ep.gate_pointer_eq
    · exact (fk _ (Or.inr (by omega)) (by omega) (by omega) (by omega)).trans ep.weight_saved_eq
    · simp only [result,affineLayerFooterResult,MachineState.write,ep.base_eq,ebias,
        Nat.add_left_cancel_iff,Nat.reduceEqDiff,↓reduceIte]
    · simp only [result,affineLayerFooterResult,MachineState.write,ep.base_eq,ep.destination_end_eq,
        Nat.add_left_cancel_iff,Nat.reduceEqDiff,↓reduceIte]
    · simp only [result,affineLayerFooterResult,MachineState.write,ep.base_eq,ecount,↓reduceIte]
    · intro i hi
      rw [fk _ (Or.inr (by omega)) (by omega) (by omega) (by omega)]
      exact ep.records_eq i hi
    · intro j
      rw [fk _ (Or.inr (by omega)) (by omega) (by omega) (by omega)]
      exact ep.outputs_eq j
    · intro i hi hm hd hw hg
      rw [fk i hi (by omega) (by omega) (by omega),ep.memory_eq i hi (by omega) (by omega) hd hw hg]
      exact readyKeep i (by rcases hi with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  · have fcost := affineLayerFooterCost_le emitted cap
      (by rw [ep.base_eq]; omega) (by rw [ep.base_eq,ebias]; omega)
      (by rw [ep.destination_end_eq]; omega) (by rw [ep.base_eq,ecount]; exact hrC)
    have w0 := wordLength_mono (show E ≤ cap by omega)
    have w39 := wordLength_mono (show E+39 ≤ cap by omega)
    have wc := wordLength_mono hrC
    have w := wordLength_pos cap
    have testCost : affineLayerTestCost s ≤ 116*wordLength cap := by
      simp only [affineLayerTestCost,h0,hcount]
      omega
    change ready.elapsed ≤ s.elapsed+affineLayerTestCost s+1600*wordLength cap at rcost
    change emitted.elapsed+affineLayerFooterCost emitted ≤ _
    have hpos := Nat.mul_pos (Nat.succ_pos (n : ℕ)) (Nat.mul_pos (lt_of_lt_of_le p.pos hpB) p.pos)
    have scale := Nat.mul_le_mul_right (wordLength cap) (Nat.succ_le_of_lt hpos)
    nlinarith only [rcost,ecost,fcost,testCost,scale]

end Autoformalization.ReLUQuadrature
