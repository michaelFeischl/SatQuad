module

public import Autoformalization.ReLUQuadrature.MachineAffineLayerLoop

import Mathlib.Data.Nat.Size

/-! Actual affine-layer header: save the scale, parse dimensions and persist the resulting row addresses. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure AffineLayerHeaderPost (before after : MachineState) (E P tag n m q O : ℕ) : Prop where
  pc_eq : after.pc=54
  halted_eq : after.halted=false
  tag_eq : after.memory (E+32)=tag
  input_width_eq : after.memory (E+33)=n
  output_width_eq : after.memory (E+34)=m
  next_eq : after.memory (E+35)=P+3+2*(n*m)+2*m
  output_eq : after.memory (E+36)=O
  bias_eq : after.memory (E+37)=P+3+2*(n*m)
  weights_eq : after.memory (E+38)=P+3
  remaining_eq : after.memory (E+39)=m
  scale_eq : after.memory (E+51)=q
  input_stream_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_stream_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a∉layerDimensionsScratch → (a<E+32 ∨ E+40≤a) → a≠E+51 →
    after.memory a=before.memory a

/-- All dimensions and addresses come from actual canonical RAM and the actual multiplication block. -/
theorem machineSteps_affineLayer_header (tail : Program) (o : Oracle) (s : MachineState)
    (E P tag n m q O cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h15 : s.memory 15=P) (h17 : s.memory 17=q) (hE : 32≤E) (hP : 32≤P)
    (htag : s.memory P=tag) (hn : s.memory (P+1)=n) (hm : s.memory (P+2)=m)
    (hO : s.memory (E+9)=O) (hparam : P+3+2*(n*m)+2*m≤E)
    (hEC : E+51≤cap) (htC : tag≤cap) (hnC : n≤cap) (hmC : m≤cap)
    (hqC : q≤cap) (hOC : O≤cap) :
    ∃ steps result, steps≤7*m.bits.length+48 ∧
      machineSteps (affineLayerBeforeLoop++tail) o steps s=some result ∧
      AffineLayerHeaderPost s result E P tag n m q O ∧
      result.elapsed≤s.elapsed+5000*(m.bits.length+1)*wordLength cap := by
  let saved := neuronStoreMetadataResult s 17 51
  have smem (a : ℕ) (ha : a≠16) (he : a≠E+51) : saved.memory a=s.memory a := by
    simp only [saved,neuronStoreMetadataResult,MachineState.write,h0,he,ha,↓reduceIte]
  have szero : saved.memory 0=E := (smem 0 (by omega) (by omega)).trans h0
  have sscale : saved.memory (E+51)=q := by
    simp only [saved,neuronStoreMetadataResult,MachineState.write,h0,↓reduceIte,h17]
  let localFrame := {saved with pc:=0,elapsed:=0}
  obtain ⟨dimFuel,r,hfuel,hr,p,rcost⟩ := machineSteps_layerDimensions [] o localFrame P tag n m cap
    rfl hh ((smem 15 (by omega) (by omega)).trans h15) hP
    ((smem P (by omega) (by omega)).trans htag)
    ((smem (P+1) (by omega) (by omega)).trans hn)
    ((smem (P+2) (by omega) (by omega)).trans hm)
    (by change saved.memory 0≤cap; rw [szero]; omega) htC hnC hmC (by omega)
  simp only [List.append_nil] at hr
  obtain ⟨de,hdim,dimCost⟩ := machineSteps_relocate affineLayerBeforeDimensions layerDimensionsPrefix
    (affineLayerSaveDimensions++affineLayerOutputSetup++tail) 3 affineLayerBeforeDimensions_length
    o dimFuel localFrame r hr saved.elapsed
  have se : localFrame.relocate 3 saved.elapsed=saved := rfl
  rw [se] at hdim
  let dim := r.relocate 3 de
  have dpc : dim.pc=27 := by change 3+r.pc=27; rw [p.pc_eq]
  have dmem (a : ℕ) (ha : a∉layerDimensionsScratch) : dim.memory a=saved.memory a := p.memory_eq a ha
  have d0 : dim.memory 0=E := (dmem 0 (by simp [layerDimensionsScratch])).trans szero
  have d9 : dim.memory 9=tag := p.tag_eq
  have d10 : dim.memory 10=n := p.input_width_eq
  have d11 : dim.memory 11=m := p.output_width_eq
  have d13 : dim.memory 13=P+3 := p.weights_eq
  have d14 : dim.memory 14=P+3+2*(n*m) := p.bias_eq
  have d15 : dim.memory 15=P+3+2*(n*m)+2*m := p.next_eq
  obtain ⟨stores,hs,spc,shh,stm,sti,sta,sto,stq,sth,stcost⟩ := machineSteps_affineStores
    affineLayerBeforeSaves (affineLayerOutputSetup++tail) o dim affineLayerDimensionSaves 27 cap
    affineLayerBeforeSaves_length dpc p.halted_eq (by rw [d0]; exact hE) (by decide) (by decide)
    (by
      intro pair hpair
      simp only [affineLayerDimensionSaves,List.mem_cons,List.not_mem_nil,or_false] at hpair
      rcases hpair with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [d0,d9,d10,d11,d13,d14,d15] <;> omega)
  have spc' : stores.pc=48 := spc
  have stkeep (a : ℕ) (ha : a≠16) (hout : ∀ pair∈affineLayerDimensionSaves, a≠E+pair.2) :
      stores.memory a=dim.memory a := by
    rw [stm]
    exact neuronStoresMemory_outside dim.memory affineLayerDimensionSaves a (by rw [d0]; exact hE) ha
      (by simpa only [d0] using hout)
  have stget (pair : ℕ × ℕ) (hpair : pair∈affineLayerDimensionSaves) :
      stores.memory (E+pair.2)=dim.memory pair.1 := by
    rw [stm,← d0]
    exact neuronStoresMemory_get dim.memory affineLayerDimensionSaves (by rw [d0]; exact hE)
      affineLayerDimensionSaves_valid affineLayerDimensionSaves_distinct pair hpair
  have st0 : stores.memory 0=E := (stkeep 0 (by omega) (by intro pair hp; omega)).trans d0
  have stO : stores.memory (E+9)=O := by
    rw [stkeep _ (by omega) (by
      intro pair hp
      simp only [affineLayerDimensionSaves,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega),
      dmem _ (not_mem_layerDimensionsScratch _ (by omega)),smem _ (by omega) (by omega)]
    exact hO
  obtain ⟨le,hl,lcost⟩ := machineSteps_neuronLoadMetadata_at affineLayerBeforeOutput
    (neuronStoreMetadata 13 36++tail) o stores 48 13 9 affineLayerBeforeOutput_length spc' shh
    (by rw [st0]; exact hE)
  let loaded := {neuronLoadMetadataResult stores 13 9 with pc:=51,elapsed:=le}
  have lkeep (a : ℕ) (ha : a≠13) (hb : a≠16) : loaded.memory a=stores.memory a := by
    simp only [loaded,neuronLoadMetadataResult,MachineState.write,ha,hb,↓reduceIte]
  have l0 : loaded.memory 0=E := (lkeep 0 (by omega) (by omega)).trans st0
  have l13 : loaded.memory 13=O := by
    change (neuronLoadMetadataResult stores 13 9).memory 13=O
    simp only [neuronLoadMetadataResult,MachineState.write,↓reduceIte,st0,stO]
  obtain ⟨fe,hf,fcost⟩ := machineSteps_neuronStoreMetadata_at
    (affineLayerBeforeOutput++neuronLoadMetadata 13 9) tail o loaded 51 13 36
    (by simp [affineLayerBeforeOutput_length,neuronLoadMetadata]) rfl shh (by decide)
  let result := {neuronStoreMetadataResult loaded 13 36 with pc:=54,elapsed:=fe}
  have fkeep (a : ℕ) (ha : a≠13) (hb : a≠16) (hc : a≠E+36) : result.memory a=stores.memory a := by
    change (neuronStoreMetadataResult loaded 13 36).memory a=_
    simp only [neuronStoreMetadataResult,MachineState.write,l0,hc,hb,↓reduceIte]
    exact lkeep a ha hb
  have fields (pair : ℕ × ℕ) (hpair : pair∈affineLayerDimensionSaves) :
      result.memory (E+pair.2)=dim.memory pair.1 := by
    have hneq : pair.2≠36 := by
      simp only [affineLayerDimensionSaves,List.mem_cons,List.not_mem_nil,or_false] at hpair
      rcases hpair with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [fkeep _ (by omega) (by omega) (by omega)]
    exact stget pair hpair
  refine ⟨3+(dimFuel+(21+6)),result,by omega,?_,?_,?_⟩
  · have first := machineSteps_neuronStoreMetadata
      (relocateProgram 3 layerDimensionsPrefix++affineLayerSaveDimensions++affineLayerOutputSetup++tail)
      o s 17 51 hp hh (by decide)
    have first' : machineSteps (affineLayerBeforeLoop++tail) o 3 s=some saved := by
      simpa only [affineLayerBeforeLoop,affineLayerBeforeOutput,affineLayerBeforeSaves,
        affineLayerBeforeDimensions,affineLayerSaveScale,List.append_assoc] using first
    have dim' : machineSteps (affineLayerBeforeLoop++tail) o dimFuel saved=some dim := by
      simpa only [affineLayerBeforeLoop,affineLayerBeforeOutput,affineLayerBeforeSaves,List.append_assoc] using hdim
    have stores' : machineSteps (affineLayerBeforeLoop++tail) o 21 dim=some stores := by
      rw [show 3*affineLayerDimensionSaves.length=21 from rfl] at hs
      simpa only [affineLayerBeforeLoop,affineLayerBeforeOutput,affineLayerSaveDimensions,List.append_assoc] using hs
    have load' : machineSteps (affineLayerBeforeLoop++tail) o 3 stores=some loaded := by
      simpa only [affineLayerBeforeLoop,affineLayerOutputSetup,List.append_assoc] using hl
    have final' : machineSteps (affineLayerBeforeLoop++tail) o 3 loaded=some result := by
      simpa only [affineLayerBeforeLoop,affineLayerOutputSetup,List.append_assoc] using hf
    rw [machineSteps_add,first',Option.bind_some,machineSteps_add,dim',Option.bind_some,
      machineSteps_add,stores',Option.bind_some,show 6=3+3 from rfl,machineSteps_add,load',Option.bind_some]
    exact final'
  · refine ⟨rfl,shh,?_,?_,?_,?_,?_,?_,?_,?_,?_,sti.trans p.input_eq,sta.trans p.answer_eq,
      sto.trans p.output_eq,stq.trans p.query_eq,sth.trans p.history_eq,?_⟩
    · exact (fields (9,32) (by simp [affineLayerDimensionSaves])).trans d9
    · exact (fields (10,33) (by simp [affineLayerDimensionSaves])).trans d10
    · exact (fields (11,34) (by simp [affineLayerDimensionSaves])).trans d11
    · exact (fields (15,35) (by simp [affineLayerDimensionSaves])).trans d15
    · change (neuronStoreMetadataResult loaded 13 36).memory (E+36)=O
      simp only [neuronStoreMetadataResult,MachineState.write,l0,↓reduceIte,l13]
    · exact (fields (14,37) (by simp [affineLayerDimensionSaves])).trans d14
    · exact (fields (13,38) (by simp [affineLayerDimensionSaves])).trans d13
    · exact (fields (11,39) (by simp [affineLayerDimensionSaves])).trans d11
    · rw [fkeep _ (by omega) (by omega) (by omega),stkeep _ (by omega) (by
        intro pair hp
        simp only [affineLayerDimensionSaves,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega),
        dmem _ (not_mem_layerDimensionsScratch _ (by omega))]
      exact sscale
    · intro a has hmeta hscale
      have ha13 : a≠13 := by
        intro he; subst a; exact has (by simp [layerDimensionsScratch])
      have ha16 : a≠16 := by
        intro he; subst a; exact has (by simp [layerDimensionsScratch])
      rw [fkeep a ha13 ha16 (by omega),stkeep a ha16 (by
        intro pair hp
        simp only [affineLayerDimensionSaves,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega),dmem a has]
      exact smem a ha16 hscale
  · have saveCost := neuronStoreMetadataCost_le s 17 51 cap (by omega) (by rw [h0]; exact hEC)
      (by rw [h17]; exact hqC)
    have loadCost := neuronLoadMetadataCost_le stores 13 9 cap (by omega)
      (by rw [st0]; omega) (by rw [st0,stO]; exact hOC)
    have finalCost := neuronStoreMetadataCost_le loaded 13 36 cap (by omega)
      (by rw [l0]; omega) (by rw [l13]; exact hOC)
    change r.elapsed≤0+2000*(m.bits.length+1)*wordLength cap at rcost
    change de+0≤saved.elapsed+r.elapsed+dimFuel*(3*wordLength 3) at dimCost
    change stores.elapsed≤de+2100*wordLength cap at stcost
    change fe≤le+neuronStoreMetadataCost loaded 13 36+9*wordLength 51 at fcost
    rw [show wordLength 3=2 from rfl] at dimCost
    rw [show wordLength 48=6 from rfl] at lcost
    rw [show wordLength 51=6 from rfl] at fcost
    have savedCost : saved.elapsed≤s.elapsed+41*wordLength cap := Nat.add_le_add_left saveCost s.elapsed
    change fe≤_
    have hw := wordLength_pos cap
    have scale := Nat.mul_le_mul_left m.bits.length hw
    nlinarith only [savedCost,dimCost,rcost,stcost,lcost,fcost,loadCost,finalCost,hfuel,hw,scale]

/-- Complete affine-layer output with the exact literal source batch, before any ReLU. -/
structure AffineLayerPost {p n m : ℕ+} {a N B : ℕ} (before after : MachineState)
    (layer : Layer p n m) (base : GateChain a N) (wiring : Fin ((n : ℕ)*B) → Fin N)
    (E P tag q L D Q C G : ℕ) : Prop where
  pc_eq : after.pc=1145
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+(layer.circuit q B).gateCount
  gate_pointer_eq : after.memory 12=G+3*(layer.circuit q B).gateCount
  tag_eq : after.memory 9=tag
  input_width_eq : after.memory 10=(n : ℕ)
  output_width_eq : after.memory 11=(m : ℕ)
  next_eq : after.memory 15=P+1+layer.parameterWords.length
  scale_eq : after.memory 17=q
  input_pointer_eq : after.memory 19=L
  weights_eq : after.memory 13=P+3+2*((m : ℕ)*(n : ℕ))
  bias_eq : after.memory 14=P+1+layer.parameterWords.length
  records_eq : ∀ i, i<3*(layer.circuit q B).gateCount →
    (base.splice (layer.circuit q B).chain wiring).1.ramWords[base.ramWords.length+i]?=
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin (m : ℕ), ∀ j : Fin B, after.memory (D+i.val*B+j.val)=
    ((base.splice (layer.circuit q B).chain wiring).2
      ((layer.circuit q B).outputs (BooleanCircuit.wordWire i j))).val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) → (i<E+32 ∨ E+52 ≤ i) →
    (i<D ∨ D+(m : ℕ)*B ≤ i) → (i<Q ∨ C ≤ i) →
    (i<G ∨ G+3*(layer.circuit q B).gateCount ≤ i) → after.memory i=before.memory i

/-- The fixed program reads actual tagged source parameters and generates the whole affine batch. -/
theorem machineSteps_affineLayer (tail : Program) (o : Oracle)
    {p n m : ℕ+} {a N B : ℕ} (layer : Layer p n m) (base : GateChain a N)
    (wiring : Fin ((n : ℕ)*B) → Fin N) (s : MachineState)
    (E P tag q L D Q T O NT NU SA SB A C G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h15 : s.memory 15=P) (h17 : s.memory 17=q)
    (h20 : s.memory 20=B) (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hL : s.memory (E+8)=L) (hD : s.memory (E+9)=D)
    (hQ : s.memory (E+10)=Q) (hT : s.memory (E+11)=T) (hO : s.memory (E+12)=O)
    (hNT : s.memory (E+13)=NT) (hNU : s.memory (E+14)=NU)
    (hSA : s.memory (E+17)=SA) (hSB : s.memory (E+18)=SB) (hA : s.memory (E+19)=A)
    (hparams : ∀ i : Fin (tag::layer.parameterWords).length,
      s.memory (P+i.val)=(tag::layer.parameterWords)[i])
    (hE : 32 ≤ E) (hP : 32 ≤ P) (hparamEnd : P+1+layer.parameterWords.length ≤ E)
    (hEL : E+64 ≤ L) (hLD : L+(n : ℕ)*B ≤ D) (hDQ : D+(m : ℕ)*B ≤ Q)
    (hQT : Q+((n : ℕ)+1)*B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT) (hNTNU : NT+B ≤ NU)
    (hNUSA : NU+2*B ≤ SA) (hSASB : SA+B ≤ SB) (hSBA : SB+B ≤ A)
    (hAC : A+((p : ℕ)+1) ≤ C) (hCG : C ≤ G) (hqB : q ≤ B) (hpB : (p : ℕ) ≤ B)
    (htagC : tag ≤ cap) (hGC : G+3*(layer.circuit q B).gateCount ≤ cap)
    (hNC : N+(layer.circuit q B).gateCount ≤ cap)
    (hinputs : ∀ i : Fin ((n : ℕ)*B), s.memory (L+i.val)=(wiring i).val) :
    ∃ steps result, steps ≤ 8000*(m : ℕ)*((n : ℕ)+1)*(B*(p : ℕ)) ∧
      machineSteps (affineLayerPrefix++tail) o steps s=some result ∧
      AffineLayerPost s result layer base wiring E P tag q L D Q C G ∧
      result.elapsed ≤ s.elapsed+8000000*(m : ℕ)*((n : ℕ)+1)*(B*(p : ℕ))*wordLength cap := by
  have hB : 0<B := lt_of_lt_of_le p.pos hpB
  have hnB := Nat.le_mul_of_pos_right (n : ℕ) hB
  have hmB := Nat.le_mul_of_pos_right (m : ℕ) hB
  have hGcap : G ≤ cap := by omega
  have hparam : P+3+2*((n : ℕ)*(m : ℕ))+2*(m : ℕ) ≤ E := by
    rw [Layer.parameterWords_length] at hparamEnd
    nlinarith only [hparamEnd]
  obtain ⟨readTag,readN,readM,readWeight,readBias,_⟩ := layer.parameterRecord_memory
    s.memory P tag [] (by
      intro i
      have hi : i.val<(tag::layer.parameterWords).length := by simpa only [List.append_nil] using i.isLt
      have h:=hparams ⟨i.val,hi⟩
      simpa only [Fin.getElem_fin,List.append_nil] using h)
  obtain ⟨headerFuel,u,hfuel,hu,up,ucost⟩ := machineSteps_affineLayer_header
    (affineLayerLoopTest++affineLayerLoopBody++affineLayerRestore++tail) o s
    E P tag n m q D cap hp hh h0 h15 h17 hE hP readTag readN readM hD hparam
    (by omega) htagC (by omega) (by omega) (by omega) (by omega)
  have um (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i<E+32 ∨ E+52 ≤ i) : u.memory i=s.memory i := by
    refine up.memory_eq i ?_ (by omega) (by omega)
    rcases hi with rfl|hi
    · simp [layerDimensionsScratch]
    · exact not_mem_layerDimensionsScratch i (by omega)
  have umeta (off : ℕ) (hoff : off<32) : u.memory (E+off)=s.memory (E+off) :=
    um _ (Or.inr (by omega)) (Or.inl (by omega))
  have ctrl (i : ℕ) (hi : i∈[0,8,12,20]) : u.memory i=s.memory i := by
    refine up.memory_eq i ?_ (Or.inl (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> omega)) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [layerDimensionsScratch]
  have weightSign (i : Fin (m : ℕ)) (j : Fin (n : ℕ)) :
      u.memory (P+3+2*(i.val*(n : ℕ)+j.val))=(decide ((layer.weight i j).val<0)).toNat := by
    have hb:=layer.parameterRecord_weight_end_le P i j
    rw [um _ (Or.inr (by omega)) (Or.inl (by omega))]
    simpa only [Fin.val_zero,Nat.add_zero,↓reduceIte,Nat.add_assoc] using readWeight i j 0
  have weightMag (i : Fin (m : ℕ)) (j : Fin (n : ℕ)) :
      u.memory (P+3+2*(i.val*(n : ℕ)+j.val)+1)=(layer.weight i j).val.natAbs := by
    have hb:=layer.parameterRecord_weight_end_le P i j
    rw [um _ (Or.inr (by omega)) (Or.inl (by omega))]
    simpa only [show (1 : Fin 2).val=1 from rfl,Nat.reduceEqDiff,↓reduceIte,Nat.add_assoc] using readWeight i j 1
  have biasSign (i : Fin (m : ℕ)) :
      u.memory (P+3+2*((n : ℕ)*(m : ℕ))+2*i.val)=(decide ((layer.bias i).val<0)).toNat := by
    have hb:=layer.parameterRecord_bias_end_le P i
    have hnm : (n : ℕ)*(m : ℕ)=(m : ℕ)*(n : ℕ) := Nat.mul_comm _ _
    rw [hnm,um _ (Or.inr (by omega)) (Or.inl (by nlinarith only [hb,hparamEnd]))]
    simpa only [Fin.val_zero,Nat.add_zero,↓reduceIte,Nat.add_assoc,Nat.mul_assoc] using readBias i 0
  have biasMag (i : Fin (m : ℕ)) :
      u.memory (P+3+2*((n : ℕ)*(m : ℕ))+2*i.val+1)=(layer.bias i).val.natAbs := by
    have hb:=layer.parameterRecord_bias_end_le P i
    have hnm : (n : ℕ)*(m : ℕ)=(m : ℕ)*(n : ℕ) := Nat.mul_comm _ _
    rw [hnm,um _ (Or.inr (by omega)) (Or.inl (by nlinarith only [hb,hparamEnd]))]
    simpa only [show (1 : Fin 2).val=1 from rfl,Nat.reduceEqDiff,↓reduceIte,Nat.add_assoc,Nat.mul_assoc] using readBias i 1
  let rows := fun i : Fin (m : ℕ) => i
  have circuitEq : affineRowsCircuit layer rows q B=layer.circuit q B := rfl
  obtain ⟨v,hv,vp,vcost⟩ := machineSteps_affineLayer_rows tail o layer rows wiring u
    E (P+3) (P+3+2*((n : ℕ)*(m : ℕ))) q L D Q T O NT NU SA SB A C G cap
    up.pc_eq up.halted_eq ((ctrl 0 (by simp)).trans h0) ((ctrl 20 (by simp)).trans h20)
    ((ctrl 8 (by simp)).trans h8) ((ctrl 12 (by simp)).trans h12)
    ((umeta 8 (by decide)).trans hL) ((umeta 10 (by decide)).trans hQ)
    ((umeta 11 (by decide)).trans hT) ((umeta 12 (by decide)).trans hO)
    ((umeta 13 (by decide)).trans hNT) ((umeta 14 (by decide)).trans hNU)
    ((umeta 17 (by decide)).trans hSA) ((umeta 18 (by decide)).trans hSB)
    ((umeta 19 (by decide)).trans hA) up.input_width_eq up.output_eq up.bias_eq up.weights_eq
    up.remaining_eq up.scale_eq (by omega) biasSign biasMag weightSign weightMag
    hE (by omega) (by omega) (by nlinarith only [hparam]) (by omega) hEL hLD hDQ hQT hTO hONT hNTNU
    hNUSA hSASB hSBA hAC hCG hqB hpB (by rw [circuitEq]; exact hGC) (by rw [circuitEq]; exact hNC)
    (by intro i; rw [um _ (Or.inr (by omega)) (Or.inr (by omega))]; exact hinputs i)
  have vm (off : ℕ) (hoff : off<36 ∨ off=51) : v.memory (E+off)=u.memory (E+off) :=
    vp.memory_eq _ (Or.inr (by omega)) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have vtag : v.memory (E+32)=tag := (vm 32 (Or.inl (by decide))).trans up.tag_eq
  have vn : v.memory (E+33)=(n : ℕ) := (vm 33 (Or.inl (by decide))).trans up.input_width_eq
  have vnout : v.memory (E+34)=(m : ℕ) := (vm 34 (Or.inl (by decide))).trans up.output_width_eq
  have vnext : v.memory (E+35)=P+1+layer.parameterWords.length := by
    rw [vm 35 (Or.inl (by decide)),up.next_eq,Layer.parameterWords_length]; ring
  have vq : v.memory (E+51)=q := (vm 51 (Or.inr rfl)).trans up.scale_eq
  have vL : v.memory (E+8)=L := (vm 8 (Or.inl (by decide))).trans ((umeta 8 (by decide)).trans hL)
  have vweight : v.memory (E+38)=P+3+2*((m : ℕ)*(n : ℕ)) := vp.weight_eq
  have vbias : v.memory (E+37)=P+1+layer.parameterWords.length := by
    rw [vp.bias_eq,Layer.parameterWords_length]; ring
  obtain ⟨result,hr,rp,rcost⟩ := machineSteps_affineLayer_exit tail o v E cap
    vp.pc_eq vp.halted_eq vp.base_eq vp.remaining_eq hE (by omega)
    (by
      intro pair hp
      simp only [affineLayerRestoreLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [vtag]; exact htagC
      · rw [vn]; omega
      · rw [vnout]; omega
      · rw [vnext]; omega
      · rw [vq]; omega
      · rw [vL]; omega
      · rw [vweight]; nlinarith only [hparam,hGcap,hCG,hAC,hSBA,hSASB,hNUSA,hNTNU,hONT,hTO,hQT,hDQ,hLD,hEL]
      · rw [vbias]; omega)
  have rk (i : ℕ) (hi : i=0 ∨ i=8 ∨ i=12 ∨ i=20 ∨ 32 ≤ i) : result.memory i=v.memory i := by
    apply rp.memory_eq
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    rcases hi with h|h|h|h|h <;> omega
  have hb : (m : ℕ).bits.length ≤ (m : ℕ) := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (m : ℕ).lt_two_pow_self
  have scale : (m : ℕ) ≤ (m : ℕ)*((n : ℕ)+1)*(B*(p : ℕ)) := by
    have hsmall : 0<((n : ℕ)+1)*(B*(p : ℕ)) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hB p.pos)
    simpa only [Nat.mul_assoc] using Nat.le_mul_of_pos_right (m : ℕ) hsmall
  refine ⟨headerFuel+affineRowsFuel layer rows q B+28,result,?_,?_,?_,?_⟩
  · have hf:=affineRowsFuel_le layer rows q B hpB
    have hmpos:=m.pos
    nlinarith only [hf,hfuel,hb,hmpos,scale]
  · have hu' : machineSteps (affineLayerPrefix++tail) o headerFuel s=some u := by
      simpa only [affineLayerPrefix_phases,List.append_assoc] using hu
    rw [machineSteps_add,machineSteps_add,hu',Option.bind_some,hv,Option.bind_some]
    exact hr
  · refine ⟨rp.pc_eq,rp.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      rp.input_eq.trans (vp.input_eq.trans up.input_stream_eq),
      rp.answer_eq.trans (vp.answer_eq.trans up.answer_eq),
      rp.output_eq.trans (vp.output_eq.trans up.output_stream_eq),
      rp.query_eq.trans (vp.query_eq.trans up.query_eq),
      rp.history_eq.trans (vp.history_eq.trans up.history_eq),?_⟩
    · exact (rk 0 (Or.inl rfl)).trans vp.base_eq
    · exact (rk 20 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans vp.width_eq
    · rw [rk 8 (Or.inr (Or.inl rfl)),vp.wire_eq,circuitEq]
    · rw [rk 12 (Or.inr (Or.inr (Or.inl rfl))),vp.gate_pointer_eq,circuitEq]
    · exact (rp.ports_eq (9,32) (by simp [affineLayerRestoreLoads])).trans vtag
    · exact (rp.ports_eq (10,33) (by simp [affineLayerRestoreLoads])).trans vn
    · exact (rp.ports_eq (11,34) (by simp [affineLayerRestoreLoads])).trans vnout
    · exact (rp.ports_eq (15,35) (by simp [affineLayerRestoreLoads])).trans vnext
    · exact (rp.ports_eq (17,51) (by simp [affineLayerRestoreLoads])).trans vq
    · exact (rp.ports_eq (19,8) (by simp [affineLayerRestoreLoads])).trans vL
    · exact (rp.ports_eq (13,38) (by simp [affineLayerRestoreLoads])).trans vweight
    · exact (rp.ports_eq (14,37) (by simp [affineLayerRestoreLoads])).trans vbias
    · intro i hi
      rw [rk _ (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))]
      have he:=vp.records_eq i (by rw [circuitEq]; exact hi)
      rw [circuitEq] at he
      unfold GateChain.ramWords
      rw [GateChain.splice_records,List.flatMap_append,List.getElem?_append_right (by omega)]
      simpa only [GateChain.ramWords,Nat.add_sub_cancel_left] using he
    · intro i j
      rw [rk _ (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),GateChain.splice_wire_val]
      exact vp.outputs_eq i j
    · intro i hi hm hd hw hg
      rw [rk i (by rcases hi with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inr h))))]
      rw [vp.memory_eq i hi (by omega) hd hw (by simpa only [circuitEq] using hg)]
      exact um i hi hm
  · have hmpos:=m.pos
    have scaleW := Nat.mul_le_mul_right (wordLength cap) scale
    have hmw := Nat.mul_le_mul_right (wordLength cap) (show 1 ≤ (m : ℕ) from hmpos)
    nlinarith only [ucost,vcost,rcost,hb,scaleW,hmw]

end Autoformalization.ReLUQuadrature
