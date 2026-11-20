module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceProductSteps
public import Autoformalization.ReLUQuadrature.CompilerWorkspace

/-! Actual source buffer-size multiplication, with restored headers and source-linear cost. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_workspaceProduct (tail : Program) (o : Oracle) (s : MachineState)
    (cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (hheaders : ∀ i : Fin 4, s.memory i.val≤cap)
    (hw : s.memory 14≤cap) (hB : s.memory 20≤cap)
    (hproduct : s.memory 14*s.memory 20≤cap) :
    ∃ steps result,
      steps≤7*(s.memory 20).bits.length+14 ∧
      machineSteps (workspaceProductPrefix++tail) o steps s=some result ∧
      result.pc=20 ∧ result.halted=false ∧ result.memory 19=s.memory 14*s.memory 20 ∧
      (∀ a, a≠4 → a≠19 → a≠24 → a≠25 → a≠26 → a≠27 → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+2000*((s.memory 20).bits.length+1)*wordLength cap := by
  let setup := workspaceProductSetupResult s
  let localFrame := {setup with pc:=0,elapsed:=0}
  have h0 : localFrame.memory 0=s.memory 14 := rfl
  have h1 : localFrame.memory 1=s.memory 20 := rfl
  obtain ⟨steps,r,hs,hr,hrpc,hrh,hrprod,hri,hra,hro,hrq,hrhist,hrmem,hrcost⟩ :=
    machineSteps_product [] o localFrame rfl hh
  rw [h0,h1] at hrprod hrcost
  rw [h1] at hs
  simp only [List.append_nil] at hr
  obtain ⟨e,hrel,hrelcost⟩ := machineSteps_relocate workspaceProductSetup productPrefix
    (workspaceProductFinish++tail) 6 rfl o steps localFrame r hr setup.elapsed
  have hentry : localFrame.relocate 6 setup.elapsed=setup := rfl
  rw [hentry] at hrel
  let actual := r.relocate 6 e
  have hacpc : actual.pc=15 := by change 6+r.pc=15; omega
  have hfinish := machineSteps_workspaceProduct_finish tail o actual hacpc hrh
  have hsaved (a : ℕ) (ha : 5≤a) : actual.memory a=setup.memory a := hrmem a ha
  have h24 : actual.memory 24=s.memory 0 := by rw [hsaved 24 (by omega)]; rfl
  have h25 : actual.memory 25=s.memory 1 := by rw [hsaved 25 (by omega)]; rfl
  have h26 : actual.memory 26=s.memory 2 := by rw [hsaved 26 (by omega)]; rfl
  have h27 : actual.memory 27=s.memory 3 := by rw [hsaved 27 (by omega)]; rfl
  let result := workspaceProductFinishResult actual
  refine ⟨6+(steps+5),result,by omega,?_,rfl,hrh,hrprod,?_,hri,hra,hro,hrq,hrhist,?_⟩
  · rw [machineSteps_add,machineSteps_workspaceProduct_setup tail o s hp hh,Option.bind_some,
      machineSteps_add]
    have hrel' : machineSteps (workspaceProductPrefix++tail) o steps setup=some actual := by
      simpa only [workspaceProductPrefix,workspaceProductBeforeFinish,List.append_assoc] using hrel
    rw [hrel',Option.bind_some]
    exact hfinish
  · intro a h4 h19 h24' h25' h26' h27'
    change (workspaceProductFinishResult actual).memory a=_
    by_cases ha0 : a=0
    · subst a; simpa [workspaceProductFinishResult,MachineState.write] using h24
    by_cases ha1 : a=1
    · subst a; simpa [workspaceProductFinishResult,MachineState.write] using h25
    by_cases ha2 : a=2
    · subst a; simpa [workspaceProductFinishResult,MachineState.write] using h26
    by_cases ha3 : a=3
    · subst a; simpa [workspaceProductFinishResult,MachineState.write] using h27
    simp only [workspaceProductFinishResult,MachineState.write,ha0,ha1,ha2,ha3,h19,↓reduceIte]
    rw [hsaved a (by omega)]
    simp only [setup,workspaceProductSetupResult,MachineState.write,ha0,ha1,h24',h25',h26',h27',↓reduceIte]
  · have hW := wordLength_pos cap
    have h0w := wordLength_mono (hheaders ⟨0,by decide⟩)
    have h1w := wordLength_mono (hheaders ⟨1,by decide⟩)
    have h2w := wordLength_mono (hheaders ⟨2,by decide⟩)
    have h3w := wordLength_mono (hheaders ⟨3,by decide⟩)
    change wordLength (s.memory 0)≤wordLength cap at h0w
    change wordLength (s.memory 1)≤wordLength cap at h1w
    change wordLength (s.memory 2)≤wordLength cap at h2w
    change wordLength (s.memory 3)≤wordLength cap at h3w
    have hww := wordLength_mono hw
    have hBw := wordLength_mono hB
    have hprodw := wordLength_mono hproduct
    have hsetupcost : workspaceProductSetupCost s≤81*wordLength cap := by
      unfold workspaceProductSetupCost
      omega
    have hfinishcost : workspaceProductFinishCost actual≤97*wordLength cap := by
      unfold workspaceProductFinishCost
      change 92+wordLength (r.memory 2)+wordLength (actual.memory 24)+wordLength (actual.memory 25)+
        wordLength (actual.memory 26)+wordLength (actual.memory 27)≤_
      rw [hrprod,h24,h25,h26,h27]
      omega
    have hscale := Nat.mul_le_mul_left (250*((s.memory 20).bits.length+1))
      (show wordLength (s.memory 14)+wordLength (s.memory 20)+2≤4*wordLength cap by omega)
    have hprodCost : r.elapsed≤1000*((s.memory 20).bits.length+1)*wordLength cap := by
      change r.elapsed≤0+_ at hrcost
      nlinarith only [hrcost,hscale]
    change e+0≤setup.elapsed+r.elapsed+steps*(3*wordLength 6) at hrelcost
    rw [show wordLength 6=3 from rfl] at hrelcost
    change e+workspaceProductFinishCost actual≤_
    change e+0≤s.elapsed+workspaceProductSetupCost s+r.elapsed+steps*(3*3) at hrelcost
    have hscaleB := Nat.mul_le_mul_left ((s.memory 20).bits.length+1) hW
    nlinarith only [hrelcost,hprodCost,hs,hsetupcost,hfinishcost,hscaleB,hW]

/-- The source B-budget absorbs the actual multiplication scan and all header save/restore work. -/
theorem Network.workspaceProduct_budget (Φ : Network) (m : ℕ) :
    7*(Φ.B m).bits.length+14≤20*Φ.S m ∧
    2000*((Φ.B m).bits.length+1)*wordLength (Φ.S m)≤4000*Φ.S m*wordLength (Φ.S m) := by
  have hb := Φ.B_le_S m
  have hB := Φ.m_add_two_le_B m
  have hbits := bits_length_le_wordLength_of_le (Nat.le_refl (Φ.B m))
  have hlog := Nat.log2_le_self (Φ.B m)
  unfold wordLength at hbits
  have hcount : (Φ.B m).bits.length+1≤2*Φ.S m := by omega
  constructor
  · omega
  · have h := Nat.mul_le_mul_right (wordLength (Φ.S m)) (Nat.mul_le_mul_left 2000 hcount)
    convert h using 1
    ring

/-- Actual initialized source headers suffice; no product value is supplied by the caller. -/
theorem machineSteps_workspaceProduct_network (tail : Program) (o : Oracle) (s : MachineState)
    (Φ : Network) (m k : ℕ) (hk : k≤m) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=m) (h1 : s.memory 1=k) (h2 : s.memory 2=Φ.p)
    (h3 : s.memory 3=Φ.f.val) (h14 : s.memory 14=Φ.maxWidth) (h20 : s.memory 20=Φ.B m) :
    ∃ steps result,
      steps≤20*Φ.S m ∧ machineSteps (workspaceProductPrefix++tail) o steps s=some result ∧
      result.pc=20 ∧ result.halted=false ∧ result.memory 19=Φ.maxWidth*Φ.B m ∧
      (∀ a, a≠4 → a≠19 → a≠24 → a≠25 → a≠26 → a≠27 → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+4000*Φ.S m*wordLength (Φ.S m) := by
  have hm := Φ.m_le_S m
  have hb := Φ.B_le_S m
  have hpB := Φ.p_add_wordLength_maxWidth_le_B m
  have hf := Φ.f.isLt
  have hwB := Φ.maxWidth_mul_B_le_S m
  have hw : Φ.maxWidth≤Φ.S m :=
    (Nat.le_mul_of_pos_right Φ.maxWidth (Φ.B_pos m)).trans hwB
  have hheaders : ∀ i : Fin 4, s.memory i.val≤Φ.S m := by
    intro i
    fin_cases i <;> simp only [h0,h1,h2,h3] <;> omega
  obtain ⟨steps,r,hs,hr,hpc,hhalt,hprod,hframe,hi,ha,ho,hq,hist,hcost⟩ :=
    machineSteps_workspaceProduct tail o s (Φ.S m) hp hh hheaders
      (by rw [h14]; exact hw) (by rw [h20]; exact hb) (by rw [h14,h20]; exact hwB)
  rw [h20] at hs hcost
  rw [h14,h20] at hprod
  obtain ⟨hsteps,hwork⟩ := Φ.workspaceProduct_budget m
  exact ⟨steps,r,hs.trans hsteps,hr,hpc,hhalt,hprod,hframe,hi,ha,ho,hq,hist,
    hcost.trans (Nat.add_le_add_left hwork s.elapsed)⟩

end Autoformalization.ReLUQuadrature
