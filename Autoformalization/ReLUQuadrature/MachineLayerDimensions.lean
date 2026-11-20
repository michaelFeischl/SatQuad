module

public import Autoformalization.ReLUQuadrature.MachineLayerDimensionsMemory
public import Autoformalization.ReLUQuadrature.ParameterRecordAccess

/-! Executable layer dimensions and weight/bias/next-record addresses from canonical RAM. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Actual loads and multiplication produce every address; no product value is supplied. -/
theorem machineSteps_layerDimensions (tail : Program) (o : Oracle) (s : MachineState)
    (P tag n m cap : ℕ) (hp : s.pc=0) (hh : s.halted=false) (h15 : s.memory 15=P)
    (hP : 32≤P) (htag : s.memory P=tag) (hn : s.memory (P+1)=n) (hm : s.memory (P+2)=m)
    (hmeta : s.memory 0≤cap) (htC : tag≤cap) (hnC : n≤cap) (hmC : m≤cap)
    (hend : P+3+2*(n*m)+2*m≤cap) :
    ∃ steps result, steps≤7*m.bits.length+18 ∧
      machineSteps (layerDimensionsPrefix++tail) o steps s=some result ∧
      LayerDimensionsPost s result P tag n m ∧
      result.elapsed≤s.elapsed+2000*(m.bits.length+1)*wordLength cap := by
  let setup := layerDimensionsSetupResult s P tag n m
  let localFrame := {setup with pc:=0,elapsed:=0}
  have h0 : localFrame.memory 0=n := rfl
  have h1 : localFrame.memory 1=m := rfl
  obtain ⟨steps,r,hs,hr,hrpc,hrh,hrprod,hri,hra,hro,hrq,hrhist,hrmem,hrcost⟩ :=
    machineSteps_product [] o localFrame rfl hh
  rw [h0,h1] at hrprod hrcost
  rw [h1] at hs
  simp only [List.append_nil] at hr
  obtain ⟨e,hrel,hrelcost⟩ := machineSteps_relocate layerDimensionsSetup productPrefix
    (layerDimensionsFinish++tail) 10 rfl o steps localFrame r hr setup.elapsed
  have hentry : localFrame.relocate 10 setup.elapsed=setup := rfl
  rw [hentry] at hrel
  let actual := r.relocate 10 e
  have hacpc : actual.pc=19 := by change 10+r.pc=19; omega
  have hfinish := machineSteps_layerDimensions_finish tail o actual hacpc hrh
  have hsaved (a : ℕ) (ha : 5≤a) : actual.memory a=setup.memory a := hrmem a ha
  have h9 : actual.memory 9=tag := by rw [hsaved 9 (by omega)]; rfl
  have h10 : actual.memory 10=n := by rw [hsaved 10 (by omega)]; rfl
  have h11 : actual.memory 11=m := by rw [hsaved 11 (by omega)]; rfl
  have h13 : actual.memory 13=P+3 := by rw [hsaved 13 (by omega)]; rfl
  have h16 : actual.memory 16=s.memory 0 := by rw [hsaved 16 (by omega)]; rfl
  have h2 : actual.memory 2=n*m := hrprod
  let result := layerDimensionsFinishResult actual
  refine ⟨10+(steps+5),result,by omega,?_,?_,?_⟩
  · rw [machineSteps_add,machineSteps_layerDimensions_setup tail o s P tag n m hp hh h15 hP htag hn hm,
      Option.bind_some,machineSteps_add]
    have hrel' : machineSteps (layerDimensionsPrefix++tail) o steps setup=some actual := by
      simpa only [layerDimensionsPrefix,layerDimensionsBeforeFinish,List.append_assoc] using hrel
    rw [hrel',Option.bind_some]
    exact hfinish
  · refine ⟨rfl,hrh,?_,?_,?_,?_,?_,?_,hri,hra,hro,hrq,hrhist,?_⟩
    · exact h9
    · exact h10
    · exact h11
    · exact h13
    · change actual.memory 13+2*actual.memory 2=_
      rw [h13,h2]
    · change actual.memory 13+2*actual.memory 2+2*actual.memory 11=_
      rw [h13,h2,h11]
    · intro a ha
      by_cases ha0 : a=0
      · subst a; exact h16
      have hsmall : 5≤a := by
        simp only [layerDimensionsScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
        omega
      change (layerDimensionsFinishResult actual).memory a=_
      rw [layerDimensionsFinish_memory _ _ (by
        simp only [layerDimensionsScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha ⊢
        tauto),hsaved a hsmall]
      exact layerDimensionsSetup_memory s P tag n m a (by
        simp only [layerDimensionsScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha ⊢
        tauto)
  · have hW := wordLength_pos cap
    have hmetaW := wordLength_mono hmeta
    have hPW := wordLength_mono (show P≤cap by omega)
    have hP1W := wordLength_mono (show P+1≤cap by omega)
    have hP2W := wordLength_mono (show P+2≤cap by omega)
    have hP3W := wordLength_mono (show P+3≤cap by omega)
    have htW := wordLength_mono htC
    have hnW := wordLength_mono hnC
    have hmW := wordLength_mono hmC
    have hprodW := wordLength_mono (show n*m≤cap by omega)
    have hdoubleW := wordLength_mono (show 2*(n*m)≤cap by omega)
    have hbiasW := wordLength_mono (show P+3+2*(n*m)≤cap by omega)
    have hdmW := wordLength_mono (show 2*m≤cap by omega)
    have hsetupcost : layerDimensionsSetupCost s P tag n m≤178*wordLength cap := by
      unfold layerDimensionsSetupCost
      omega
    have hfinishcost : layerDimensionsFinishCost actual≤123*wordLength cap := by
      simp only [layerDimensionsFinishCost,h2,h13,h11,h16]
      omega
    have hscale := Nat.mul_le_mul_left (250*(m.bits.length+1))
      (show wordLength n+wordLength m+2≤4*wordLength cap by omega)
    have hprodCost : r.elapsed≤1000*(m.bits.length+1)*wordLength cap := by
      change r.elapsed≤0+_ at hrcost
      nlinarith only [hrcost,hscale]
    change e+0≤setup.elapsed+r.elapsed+steps*(3*wordLength 10) at hrelcost
    rw [show wordLength 10=4 from rfl] at hrelcost
    change e+layerDimensionsFinishCost actual≤_
    change e+0≤s.elapsed+layerDimensionsSetupCost s P tag n m+r.elapsed+steps*(3*4) at hrelcost
    have hscaleB := Nat.mul_le_mul_left (m.bits.length+1) hW
    nlinarith only [hrelcost,hprodCost,hs,hsetupcost,hfinishcost,hscaleB,hW]

/-- Canonical parameter RAM supplies all dimensions; coefficient magnitudes are never cost premises. -/
theorem machineSteps_layerDimensions_source {p n m : ℕ+} (A : Layer p n m)
    (tag : Bool) (rest : List ℕ) (tail : Program) (o : Oracle) (s : MachineState) (P cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h15 : s.memory 15=P) (hP : 32≤P)
    (hmem : ∀ i : Fin (tag.toNat::(A.parameterWords++rest)).length,
      s.memory (P+i.val)=(tag.toNat::(A.parameterWords++rest))[i])
    (hmeta : s.memory 0≤cap) (hend : P+1+A.parameterWords.length≤cap) :
    ∃ steps result, steps≤7*(m : ℕ).bits.length+18 ∧
      machineSteps (layerDimensionsPrefix++tail) o steps s=some result ∧
      LayerDimensionsPost s result P tag.toNat n m ∧
      result.elapsed≤s.elapsed+2000*((m : ℕ).bits.length+1)*wordLength cap ∧
      result.memory 15=P+1+A.parameterWords.length ∧
      (∀ i : Fin (m : ℕ), ∀ j : Fin (n : ℕ), ∀ d : Fin 2,
        result.memory (result.memory 13+2*(i.val*(n : ℕ)+j.val)+d.val)=
          if d.val=0 then (decide ((A.weight i j).val<0)).toNat else (A.weight i j).val.natAbs) ∧
      (∀ i : Fin (m : ℕ), ∀ d : Fin 2,
        result.memory (result.memory 14+2*i.val+d.val)=
          if d.val=0 then (decide ((A.bias i).val<0)).toNat else (A.bias i).val.natAbs) ∧
      (∀ i : Fin rest.length, result.memory (result.memory 15+i.val)=rest[i]) := by
  obtain ⟨htag,hn,hm,hweight,hbias,hrest⟩ := A.parameterRecord_memory s.memory P tag.toNat rest hmem
  have hbound : P+3+2*((n : ℕ)*(m : ℕ))+2*(m : ℕ)≤cap := by
    rw [A.parameterWords_length] at hend
    nlinarith only [hend]
  have hnC : (n : ℕ)≤cap := by
    have h := Nat.le_mul_of_pos_right (n : ℕ) m.pos
    omega
  have hmC : (m : ℕ)≤cap := by omega
  have htC : tag.toNat≤cap := by
    cases tag
    · exact Nat.zero_le _
    · change 1≤cap
      omega
  obtain ⟨steps,r,hs,hr,post,hcost⟩ := machineSteps_layerDimensions tail o s P tag.toNat n m cap
    hp hh h15 hP htag hn hm hmeta htC hnC hmC hbound
  have hnext : r.memory 15=P+1+A.parameterWords.length := by
    rw [post.next_eq,A.parameterWords_length]
    ring
  refine ⟨steps,r,hs,hr,post,hcost,hnext,?_,?_,?_⟩
  · intro i j d
    rw [post.weights_eq,post.memory_eq _ (not_mem_layerDimensionsScratch _ (by omega))]
    have he : P+3+2*(i.val*(n : ℕ)+j.val)+d.val=P+(3+2*(i.val*(n : ℕ)+j.val)+d.val) := by omega
    rw [he]
    exact hweight i j d
  · intro i d
    rw [post.bias_eq,post.memory_eq _ (not_mem_layerDimensionsScratch _ (by omega))]
    have he : P+3+2*((n : ℕ)*(m : ℕ))+2*i.val+d.val=
        P+(3+2*(m : ℕ)*(n : ℕ)+2*i.val+d.val) := by ring
    rw [he]
    exact hbias i d
  · intro i
    rw [hnext,post.memory_eq _ (not_mem_layerDimensionsScratch _ (by omega))]
    exact hrest i

end Autoformalization.ReLUQuadrature
