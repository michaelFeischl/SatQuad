module

public import Autoformalization.ReLUQuadrature.MachineThresholdCompileMemory

/-! Real final backend controls, with metadata reads completed before the primary count is formed. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def thresholdFinishScratch : List ℕ := [0,1,16,17,18,19,20]

theorem machineSteps_thresholdFinish (pre tail : Program) (o : Oracle) (s : MachineState)
    (E m k A N out cap : ℕ) (hlen : pre.length=238) (hp : s.pc=238) (hh : s.halted=false)
    (h0 : s.memory 0=E) (h8 : s.memory 8=N) (h21 : s.memory 21=out)
    (hE : 32≤E) (hm : s.memory E=m) (hk : s.memory (E+1)=k) (hA : s.memory (E+20)=A)
    (hEC : E+20≤cap) (hprimaryC : m+k≤cap) (hAC : A≤cap) (hNC : N≤cap) (houtC : out≤cap) :
    ∃ r, machineSteps (pre++thresholdFinish++tail) o 12 s=some r ∧
      r.pc=250 ∧ r.halted=false ∧ r.memory 0=m ∧ r.memory 1=k ∧ r.memory 16=m+k ∧
      r.memory 17=N ∧ r.memory 18=N-(m+k) ∧ r.memory 19=A ∧ r.memory 20=out ∧
      (∀ a, a∉thresholdFinishScratch → r.memory a=s.memory a) ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      r.elapsed≤s.elapsed+600*wordLength cap := by
  let saved := thresholdFinishSavesResult s
  have sm (a : ℕ) (h17a : a≠17) (h20a : a≠20) : saved.memory a=s.memory a := by
    simp [saved,thresholdFinishSavesResult,MachineState.write,h17a,h20a]
  have s0 : saved.memory 0=E := (sm 0 (by decide) (by decide)).trans h0
  have sk : saved.memory (E+1)=k := (sm _ (by omega) (by omega)).trans hk
  have sA : saved.memory (E+20)=A := (sm _ (by omega) (by omega)).trans hA
  have s17 : saved.memory 17=N := by simp [saved,thresholdFinishSavesResult,MachineState.write,h8]
  have s20 : saved.memory 20=out := by simp [saved,thresholdFinishSavesResult,MachineState.write,h21]
  obtain ⟨loaded,hl,lpc,lh,lmem,li,la,lo,lq,lhist,lcost⟩ := machineSteps_neuronLoads
    (pre++thresholdFinishSaves) (thresholdFinishCounts++tail) o saved thresholdFinishLoads 240 cap
    (by simp [hlen,thresholdFinishSaves]) rfl hh (by rw [s0]; exact hE) (by decide)
    (by
      intro pair hpair
      simp only [thresholdFinishLoads,List.mem_cons,List.not_mem_nil,or_false] at hpair
      rcases hpair with rfl|rfl
      all_goals simp only [s0,sA,sk]
      all_goals omega)
  have lk (a : ℕ) (h16a : a≠16) (h19a : a≠19) (h1a : a≠1) : loaded.memory a=saved.memory a := by
    rw [lmem]
    apply neuronLoadsMemory_outside _ _ _ h16a
    intro pair hpair
    simp only [thresholdFinishLoads,List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl|rfl
    · exact h19a
    · exact h1a
  have lg (pair : ℕ × ℕ) (hpair : pair∈thresholdFinishLoads) : loaded.memory pair.1=saved.memory (E+pair.2) := by
    rw [lmem]
    simpa only [s0] using neuronLoadsMemory_get saved.memory thresholdFinishLoads
      (by rw [s0]; exact hE) thresholdFinishLoads_valid thresholdFinishLoads_distinct pair hpair
  have l0 : loaded.memory 0=E := (lk 0 (by decide) (by decide) (by decide)).trans s0
  have lm : loaded.memory E=m := (lk E (by omega) (by omega) (by omega)).trans
    ((sm E (by omega) (by omega)).trans hm)
  have l1 : loaded.memory 1=k := (lg (1,1) (by simp [thresholdFinishLoads])).trans sk
  have l19 : loaded.memory 19=A := (lg (19,20) (by simp [thresholdFinishLoads])).trans sA
  have l17 : loaded.memory 17=N := (lk 17 (by decide) (by decide) (by decide)).trans s17
  have l20 : loaded.memory 20=out := (lk 20 (by decide) (by decide) (by decide)).trans s20
  let result := thresholdFinishCountsResult loaded E m k N
  have last := machineSteps_thresholdFinish_counts
    (pre++thresholdFinishSaves++neuronLoadsProgram thresholdFinishLoads) tail o loaded E m k N
    (by simp [hlen,thresholdFinishSaves,neuronLoadsProgram_length,thresholdFinishLoads]) lpc lh l0 lm l1 l17
  refine ⟨result,?_,rfl,lh,?_,?_,?_,?_,?_,?_,?_,?_,li,la,lo,lq,lhist,?_⟩
  · have hs : machineSteps (pre++thresholdFinish++tail) o 2 s=some saved := by
      simpa only [thresholdFinish,List.append_assoc] using machineSteps_thresholdFinish_saves pre
        (neuronLoadsProgram thresholdFinishLoads++thresholdFinishCounts++tail) o s hlen hp hh
    have hl' : machineSteps (pre++thresholdFinish++tail) o 6 saved=some loaded := by
      simpa only [thresholdFinish,List.append_assoc,show 3*thresholdFinishLoads.length=6 from rfl] using hl
    have hf : machineSteps (pre++thresholdFinish++tail) o 4 loaded=some result := by
      simpa only [thresholdFinish,List.append_assoc] using last
    rw [show (12:ℕ)=2+(6+4) from rfl,machineSteps_add,hs,Option.bind_some,
      machineSteps_add,hl',Option.bind_some]
    exact hf
  · simp [result,thresholdFinishCountsResult,MachineState.write]
  · simp [result,thresholdFinishCountsResult,MachineState.write,l1]
  · simp [result,thresholdFinishCountsResult,MachineState.write]
  · simp [result,thresholdFinishCountsResult,MachineState.write,l17]
  · simp [result,thresholdFinishCountsResult,MachineState.write]
  · simp [result,thresholdFinishCountsResult,MachineState.write,l19]
  · simp [result,thresholdFinishCountsResult,MachineState.write,l20]
  · intro a ha
    simp only [thresholdFinishScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
    obtain ⟨h0a,h1a,h16a,h17a,h18a,h19a,h20a⟩ := ha
    change (thresholdFinishCountsResult loaded E m k N).memory a=s.memory a
    simp only [thresholdFinishCountsResult,MachineState.write,h0a,h16a,h18a,↓reduceIte]
    exact (lk a h16a h19a h1a).trans (sm a h17a h20a)
  · have W := wordLength_pos cap
    have WE := wordLength_mono (show E≤cap by omega)
    have WM := wordLength_mono (show m≤cap by omega)
    have WK := wordLength_mono (show k≤cap by omega)
    have WN := wordLength_mono hNC
    have WO := wordLength_mono houtC
    have WP := wordLength_mono hprimaryC
    have sc : saved.elapsed≤s.elapsed+57*wordLength cap := by
      change s.elapsed+55+wordLength (s.memory 21)+wordLength (s.memory 8)≤_
      rw [h21,h8]
      omega
    have fc : thresholdFinishCountsCost E m k N≤112*wordLength cap := by
      unfold thresholdFinishCountsCost
      omega
    change loaded.elapsed≤saved.elapsed+300*wordLength cap at lcost
    change loaded.elapsed+thresholdFinishCountsCost E m k N≤_
    omega

end Autoformalization.ReLUQuadrature
