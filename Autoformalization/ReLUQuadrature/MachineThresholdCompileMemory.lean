module

public import Autoformalization.ReLUQuadrature.MachineThresholdCompileSteps

/-! Actual threshold-reference and comparator-entry preparation from persistent metadata. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem thresholdRangeLoads_valid :
    ∀ p∈thresholdRangeLoads, p.1<32 ∧ p.1≠0 ∧ p.1≠16 := by decide
theorem thresholdRangeLoads_distinct :
    thresholdRangeLoads.Pairwise (fun a b => a.1≠b.1) := by decide
theorem thresholdFinishLoads_valid :
    ∀ p∈thresholdFinishLoads, p.1<32 ∧ p.1≠0 ∧ p.1≠16 := by decide
theorem thresholdFinishLoads_distinct :
    thresholdFinishLoads.Pairwise (fun a b => a.1≠b.1) := by decide

theorem machineSteps_thresholdRange_setup (tail : Program) (o : Oracle) (s : MachineState)
    (E m k L cap : ℕ) (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (hE : 32≤E) (hm : s.memory E=m) (hk : s.memory (E+1)=k) (hL : s.memory (E+8)=L)
    (hEC : E+8≤cap) (hmC : m≤cap) (hkC : k≤cap) (hLC : L≤cap) :
    ∃ r, machineSteps (thresholdRangeSetup++tail) o 9 s=some r ∧
      r.pc=9 ∧ r.halted=false ∧ r.memory 4=k ∧ r.memory 5=L ∧ r.memory 6=m ∧
      (∀ a, a≠4 → a≠5 → a≠6 → a≠16 → r.memory a=s.memory a) ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      r.elapsed≤s.elapsed+450*wordLength cap := by
  obtain ⟨r,hr,rpc,rh,rm,ri,ra,ro,rq,rhist,cost⟩ := machineSteps_neuronLoads [] tail o s
    thresholdRangeLoads 0 cap rfl hp hh (by rw [h0]; exact hE) (by decide)
    (by
      intro pair hpair
      simp only [thresholdRangeLoads,List.mem_cons,List.not_mem_nil,or_false] at hpair
      rcases hpair with rfl|rfl|rfl
      all_goals simp only [h0,Nat.add_zero,hm,hk,hL]
      all_goals omega)
  have get (pair : ℕ × ℕ) (hpair : pair∈thresholdRangeLoads) : r.memory pair.1=s.memory (E+pair.2) := by
    rw [rm]
    simpa only [h0] using neuronLoadsMemory_get s.memory thresholdRangeLoads (by rw [h0]; exact hE)
      thresholdRangeLoads_valid thresholdRangeLoads_distinct pair hpair
  refine ⟨r,?_,rpc,rh,(get (4,1) (by simp [thresholdRangeLoads])).trans hk,
    (get (5,8) (by simp [thresholdRangeLoads])).trans hL,?_,?_,ri,ra,ro,rq,rhist,cost⟩
  · simpa only [List.nil_append,show 3*thresholdRangeLoads.length=9 from rfl,thresholdRangeSetup] using hr
  · simpa only [Nat.add_zero] using (get (6,0) (by simp [thresholdRangeLoads])).trans (by simpa using hm)
  · intro a h4 h5 h6 h16
    rw [rm]
    apply neuronLoadsMemory_outside _ _ _ h16
    intro pair hpair
    simp only [thresholdRangeLoads,List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl|rfl|rfl
    · exact h4
    · exact h5
    · exact h6

theorem machineSteps_thresholdCompare_setup (pre tail : Program) (o : Oracle) (s : MachineState)
    (E k Lend R cap : ℕ) (hlen : pre.length=16) (hp : s.pc=16) (hh : s.halted=false)
    (h0 : s.memory 0=E) (h5 : s.memory 5=Lend) (h18 : s.memory 18=R)
    (hE : 32≤E) (hk : s.memory (E+1)=k)
    (hEC : E+1≤cap) (hkC : k≤cap) (hLC : Lend≤cap) (hRC : R≤cap) :
    ∃ r, machineSteps (pre++thresholdCompareSetup++tail) o 5 s=some r ∧
      r.pc=21 ∧ r.halted=false ∧ r.memory 4=Lend ∧ r.memory 5=R+k ∧ r.memory 7=k ∧
      (∀ a, a≠4 → a≠5 → a≠7 → a≠16 → r.memory a=s.memory a) ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      r.elapsed≤s.elapsed+200*wordLength cap := by
  let first := thresholdCompareCopyResult s
  have f0 : first.memory 0=E := by simp [first,thresholdCompareCopyResult,MachineState.write,h0]
  have fk : first.memory (E+1)=k := by
    simp [first,thresholdCompareCopyResult,MachineState.write,show E+1≠4 by omega,hk]
  obtain ⟨e,hl,hcost⟩ := machineSteps_neuronLoadMetadata_at (pre++[.copy 4 5]) ([.add 5 18 7]++tail)
    o first 17 7 1 (by simp [hlen]) rfl hh (by rw [f0]; exact hE)
  let loaded := {neuronLoadMetadataResult first 7 1 with pc:=20,elapsed:=e}
  have l7 : loaded.memory 7=k := by
    simp [loaded,neuronLoadMetadataResult,MachineState.write,f0,fk]
  have l18 : loaded.memory 18=R := by
    simp [loaded,neuronLoadMetadataResult,first,thresholdCompareCopyResult,MachineState.write,h18]
  have l4 : loaded.memory 4=Lend := by
    simp [loaded,neuronLoadMetadataResult,first,thresholdCompareCopyResult,MachineState.write,h5]
  let result := thresholdCompareAddResult loaded
  have last := machineSteps_thresholdCompare_add (pre++[.copy 4 5]++neuronLoadMetadata 7 1) tail o loaded
    (by simp [hlen,neuronLoadMetadata]) rfl hh
  refine ⟨result,?_,rfl,hh,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · have hfirst : machineSteps (pre++thresholdCompareSetup++tail) o 1 s=some first := by
      simpa only [thresholdCompareSetup,List.append_assoc] using
        machineSteps_thresholdCompare_copy pre (neuronLoadMetadata 7 1++([.add 5 18 7]++tail)) o s hlen hp hh
    have hload : machineSteps (pre++thresholdCompareSetup++tail) o 3 first=some loaded := by
      simpa only [thresholdCompareSetup,List.append_assoc] using hl
    have hlast : machineSteps (pre++thresholdCompareSetup++tail) o 1 loaded=some result := by
      simpa only [thresholdCompareSetup,List.append_assoc] using last
    rw [show (5:ℕ)=1+(3+1) from rfl,machineSteps_add,hfirst,Option.bind_some,
      machineSteps_add,hload,Option.bind_some]
    exact hlast
  · simp [result,thresholdCompareAddResult,MachineState.write,l4]
  · simp [result,thresholdCompareAddResult,MachineState.write,l18,l7]
  · simp [result,thresholdCompareAddResult,MachineState.write,l7]
  · intro a h4 h5 h7 h16
    simp [result,thresholdCompareAddResult,loaded,neuronLoadMetadataResult,first,
      thresholdCompareCopyResult,MachineState.write,h4,h5,h7,h16]
  · have lc := neuronLoadMetadataCost_le first 7 1 cap (by omega) (by rw [f0]; exact hEC)
      (by rw [f0,fk]; exact hkC)
    have WL := wordLength_mono hLC
    have WR := wordLength_mono hRC
    have WK := wordLength_mono hkC
    have W := wordLength_pos cap
    rw [show wordLength 17=5 from rfl] at hcost
    change e≤s.elapsed+18+wordLength (s.memory 5)+neuronLoadMetadataCost first 7 1+9*5 at hcost
    rw [h5] at hcost
    change e+23+wordLength (loaded.memory 18)+wordLength (loaded.memory 7)≤_
    rw [l18,l7]
    omega

end Autoformalization.ReLUQuadrature
