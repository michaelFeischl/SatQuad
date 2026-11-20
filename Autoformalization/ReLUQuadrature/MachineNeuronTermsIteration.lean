module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsProduct

/-! The actual coefficient-loop footer advances real saved addresses and branches back. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def neuronTermsReturnCost (s : MachineState) : ℕ :=
  135+wordLength (s.memory 0)+wordLength (s.memory 0+46)+wordLength (s.memory 6)
def neuronTermsReturnResult (s : MachineState) : MachineState :=
  {(s.write 16 (s.memory 0+46)).write (s.memory 0+46) (s.memory 6) with
    pc:=102,elapsed:=s.elapsed+neuronTermsReturnCost s}

theorem machineSteps_neuronTerms_return (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=716) (hp : s.pc=716) (hh : s.halted=false) :
    machineSteps (pre++neuronStoreMetadata 6 46++[.jump 102]++tail) o 4 s=
      some (neuronTermsReturnResult s) := by
  simp [neuronStoreMetadata,neuronTermsReturnResult,neuronTermsReturnCost,
    machineSteps,machineStep,hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.getElem?_append]
  constructor
  · funext a
    by_cases h16 : a=16 <;> simp [h16]
  · omega

def neuronTermsFooterResult (s : MachineState) : MachineState :=
  neuronTermsReturnResult (neuronInputUpdateResult (neuronParameterUpdateResult (neuronCountUpdateResult s)))

theorem neuronTermsFooter_phases : neuronTermsFooter=
    neuronCountUpdate++neuronParameterUpdate++neuronInputUpdate++neuronStoreMetadata 6 46++[.jump 102] := by
  simp [neuronTermsFooter,neuronCountUpdate,neuronParameterUpdate,neuronInputUpdate,List.append_assoc]

/-- All four persistent controls are changed by real stores; the final jump returns to the test. -/
theorem machineSteps_neuronTerms_footer (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=693) (hp : s.pc=693) (hh : s.halted=false) (hE : 32 ≤ s.memory 0) :
    machineSteps (pre++neuronTermsFooter++tail) o 27 s=some (neuronTermsFooterResult s) := by
  let c := neuronCountUpdateResult s
  let p := neuronParameterUpdateResult c
  let a := neuronInputUpdateResult p
  have c0 : c.memory 0=s.memory 0 := by
    simp (disch := omega) [c,neuronCountUpdateResult,MachineState.write]
  have p0 : p.memory 0=s.memory 0 := by
    simp (disch := omega) [p,neuronParameterUpdateResult,MachineState.write,c0]
  have hc := machineSteps_neuronTerms_count_update pre
    (neuronParameterUpdate++neuronInputUpdate++neuronStoreMetadata 6 46++[.jump 102]++tail)
    o s hlen hp hh hE
  have hpRun := machineSteps_neuronTerms_parameter_update (pre++neuronCountUpdate)
    (neuronInputUpdate++neuronStoreMetadata 6 46++[.jump 102]++tail) o c
    (by simp [hlen,neuronCountUpdate,neuronLoadMetadata,neuronStoreMetadata]) rfl hh (by omega)
  have haRun := machineSteps_neuronTerms_input_update (pre++neuronCountUpdate++neuronParameterUpdate)
    (neuronStoreMetadata 6 46++[.jump 102]++tail) o p
    (by simp [hlen,neuronCountUpdate,neuronParameterUpdate,neuronLoadMetadata,neuronStoreMetadata]) rfl hh (by omega)
  have hr := machineSteps_neuronTerms_return (pre++neuronCountUpdate++neuronParameterUpdate++neuronInputUpdate)
    tail o a (by simp [hlen,neuronCountUpdate,neuronParameterUpdate,neuronInputUpdate,neuronLoadMetadata,neuronStoreMetadata]) rfl hh
  change machineSteps _ o (8+(8+(7+4))) s=_
  simp only [neuronTermsFooter_phases,List.append_assoc] at hc hpRun haRun hr ⊢
  rw [machineSteps_add,hc,Option.bind_some,machineSteps_add,hpRun,Option.bind_some,
    machineSteps_add,haRun,Option.bind_some]
  exact hr

theorem neuronCountUpdateResult_memory (s : MachineState) (i : ℕ) :
    (neuronCountUpdateResult s).memory i=
      if i=s.memory 0+43 then s.memory (s.memory 0+43)-1 else
      if i=22 then 1 else if i=13 then s.memory (s.memory 0+43)-1 else
      if i=16 then s.memory 0+43 else s.memory i := rfl

theorem neuronParameterUpdateResult_memory (s : MachineState) (i : ℕ) :
    (neuronParameterUpdateResult s).memory i=
      if i=s.memory 0+44 then s.memory (s.memory 0+44)+2 else
      if i=22 then 2 else if i=13 then s.memory (s.memory 0+44)+2 else
      if i=16 then s.memory 0+44 else s.memory i := rfl

theorem neuronInputUpdateResult_memory (s : MachineState) (i : ℕ) :
    (neuronInputUpdateResult s).memory i=
      if i=s.memory 0+45 then s.memory (s.memory 0+45)+s.memory 20 else
      if i=13 then s.memory (s.memory 0+45)+s.memory 20 else
      if i=16 then s.memory 0+45 else s.memory i := rfl

theorem neuronTermsReturnResult_memory (s : MachineState) (i : ℕ) :
    (neuronTermsReturnResult s).memory i=
      if i=s.memory 0+46 then s.memory 6 else
      if i=16 then s.memory 0+46 else s.memory i := rfl

/-- Exact footer heap map, including scratch values, independent of any compiler correctness premise. -/
theorem neuronTermsFooterResult_memory (s : MachineState) (hE : 32 ≤ s.memory 0) (i : ℕ) :
    (neuronTermsFooterResult s).memory i=
      if i=s.memory 0+46 then s.memory 6 else
      if i=16 then s.memory 0+46 else
      if i=s.memory 0+45 then s.memory (s.memory 0+45)+s.memory 20 else
      if i=13 then s.memory (s.memory 0+45)+s.memory 20 else
      if i=s.memory 0+44 then s.memory (s.memory 0+44)+2 else
      if i=22 then 2 else
      if i=s.memory 0+43 then s.memory (s.memory 0+43)-1 else s.memory i := by
  let c := neuronCountUpdateResult s
  let p := neuronParameterUpdateResult c
  let a := neuronInputUpdateResult p
  have cm (j : ℕ) (h13 : j≠13) (h16 : j≠16) (h22 : j≠22) (h43 : j≠s.memory 0+43) : c.memory j=s.memory j := by
    simp only [c,neuronCountUpdateResult_memory,h13,h16,h22,h43,↓reduceIte]
  have c0 := cm 0 (by decide) (by decide) (by decide) (by omega)
  have c20 := cm 20 (by decide) (by decide) (by decide) (by omega)
  have c44 := cm (s.memory 0+44) (by omega) (by omega) (by omega) (by omega)
  have c45 := cm (s.memory 0+45) (by omega) (by omega) (by omega) (by omega)
  have pm (j : ℕ) (h13 : j≠13) (h16 : j≠16) (h22 : j≠22) (h44 : j≠s.memory 0+44) : p.memory j=c.memory j := by
    simp only [p,neuronParameterUpdateResult_memory,c0,h13,h16,h22,h44,↓reduceIte]
  have p0 : p.memory 0=s.memory 0 := (pm 0 (by decide) (by decide) (by decide) (by omega)).trans c0
  have p20 : p.memory 20=s.memory 20 := (pm 20 (by decide) (by decide) (by decide) (by omega)).trans c20
  have p45 : p.memory (s.memory 0+45)=s.memory (s.memory 0+45) :=
    (pm _ (by omega) (by omega) (by omega) (by omega)).trans c45
  have am (j : ℕ) (h13 : j≠13) (h16 : j≠16) (h45 : j≠s.memory 0+45) : a.memory j=p.memory j := by
    simp only [a,neuronInputUpdateResult_memory,p0,h13,h16,h45,↓reduceIte]
  have a0 : a.memory 0=s.memory 0 := (am 0 (by decide) (by decide) (by omega)).trans p0
  have a6 : a.memory 6=s.memory 6 := (am 6 (by decide) (by decide) (by omega)).trans
    ((pm 6 (by decide) (by decide) (by decide) (by omega)).trans (cm 6 (by decide) (by decide) (by decide) (by omega)))
  change (neuronTermsReturnResult a).memory i=_
  rw [neuronTermsReturnResult_memory,a0,a6]
  by_cases h46 : i=s.memory 0+46
  · simp only [h46,↓reduceIte]
  · simp only [h46,↓reduceIte]
    by_cases h16 : i=16
    · simp only [h16,↓reduceIte]
    · simp only [h16,↓reduceIte]
      change (neuronInputUpdateResult p).memory i=_
      rw [neuronInputUpdateResult_memory,p0,p45,p20]
      simp only [h16,↓reduceIte]
      by_cases h45 : i=s.memory 0+45
      · simp only [h45,↓reduceIte]
      · simp only [h45,↓reduceIte]
        by_cases h13 : i=13
        · simp only [h13,↓reduceIte]
        · simp only [h13,↓reduceIte]
          change (neuronParameterUpdateResult c).memory i=_
          rw [neuronParameterUpdateResult_memory,c0,c44]
          simp only [h13,h16,↓reduceIte]
          by_cases h44 : i=s.memory 0+44
          · simp only [h44,↓reduceIte]
          · simp only [h44,↓reduceIte]
            by_cases h22 : i=22
            · simp only [h22,↓reduceIte]
            · simp only [h22,↓reduceIte]
              exact neuronCountUpdateResult_memory s i |>.trans (by simp only [h13,h16,h22,↓reduceIte])

theorem neuronTermsFooterResult_cost (s : MachineState) (cap : ℕ) (hE : 32 ≤ s.memory 0)
    (hEC : s.memory 0+46 ≤ cap) (hcount : s.memory (s.memory 0+43) ≤ cap)
    (hparam : s.memory (s.memory 0+44)+2 ≤ cap)
    (hinput : s.memory (s.memory 0+45)+s.memory 20 ≤ cap) (hdest : s.memory 6 ≤ cap) :
    (neuronTermsFooterResult s).elapsed ≤ s.elapsed+1000*wordLength cap := by
  let c := neuronCountUpdateResult s
  let p := neuronParameterUpdateResult c
  let a := neuronInputUpdateResult p
  have cm (j : ℕ) (h13 : j≠13) (h16 : j≠16) (h22 : j≠22) (h43 : j≠s.memory 0+43) : c.memory j=s.memory j := by
    simp only [c,neuronCountUpdateResult_memory,h13,h16,h22,h43,↓reduceIte]
  have c0 := cm 0 (by decide) (by decide) (by decide) (by omega)
  have c20 := cm 20 (by decide) (by decide) (by decide) (by omega)
  have c44 := cm (s.memory 0+44) (by omega) (by omega) (by omega) (by omega)
  have c45 := cm (s.memory 0+45) (by omega) (by omega) (by omega) (by omega)
  have pm (j : ℕ) (h13 : j≠13) (h16 : j≠16) (h22 : j≠22) (h44 : j≠s.memory 0+44) : p.memory j=c.memory j := by
    simp only [p,neuronParameterUpdateResult_memory,c0,h13,h16,h22,h44,↓reduceIte]
  have p0 : p.memory 0=s.memory 0 := (pm 0 (by decide) (by decide) (by decide) (by omega)).trans c0
  have p20 : p.memory 20=s.memory 20 := (pm 20 (by decide) (by decide) (by decide) (by omega)).trans c20
  have p45 : p.memory (s.memory 0+45)=s.memory (s.memory 0+45) :=
    (pm _ (by omega) (by omega) (by omega) (by omega)).trans c45
  have am (j : ℕ) (h13 : j≠13) (h16 : j≠16) (h45 : j≠s.memory 0+45) : a.memory j=p.memory j := by
    simp only [a,neuronInputUpdateResult_memory,p0,h13,h16,h45,↓reduceIte]
  have a0 : a.memory 0=s.memory 0 := (am 0 (by decide) (by decide) (by omega)).trans p0
  have a6 : a.memory 6=s.memory 6 := (am 6 (by decide) (by decide) (by omega)).trans
    ((pm 6 (by decide) (by decide) (by decide) (by omega)).trans (cm 6 (by decide) (by decide) (by decide) (by omega)))
  have hW := wordLength_pos cap
  have h0 := wordLength_mono (show s.memory 0 ≤ cap by omega)
  have h43 := wordLength_mono (show s.memory 0+43 ≤ cap by omega)
  have h44 := wordLength_mono (show s.memory 0+44 ≤ cap by omega)
  have h45 := wordLength_mono (show s.memory 0+45 ≤ cap by omega)
  have h46 := wordLength_mono hEC
  have hc := wordLength_mono hcount
  have hcm := wordLength_mono (show s.memory (s.memory 0+43)-1 ≤ cap by omega)
  have hp := wordLength_mono (show s.memory (s.memory 0+44) ≤ cap by omega)
  have hpp := wordLength_mono hparam
  have hi := wordLength_mono (show s.memory (s.memory 0+45) ≤ cap by omega)
  have hib := wordLength_mono hinput
  have hB := wordLength_mono (show s.memory 20 ≤ cap by omega)
  have hd := wordLength_mono hdest
  have ccost : neuronCountUpdateCost s ≤ 285*wordLength cap := by unfold neuronCountUpdateCost; omega
  have pcost : neuronParameterUpdateCost c ≤ 288*wordLength cap := by
    rw [neuronParameterUpdateCost,c0,c44]; omega
  have acost : neuronInputUpdateCost p ≤ 257*wordLength cap := by
    rw [neuronInputUpdateCost,p0,p20,p45]; omega
  have rcost : neuronTermsReturnCost a ≤ 138*wordLength cap := by
    rw [neuronTermsReturnCost,a0,a6]; omega
  change s.elapsed+neuronCountUpdateCost s+neuronParameterUpdateCost c+
    neuronInputUpdateCost p+neuronTermsReturnCost a ≤ _
  omega

end Autoformalization.ReLUQuadrature
