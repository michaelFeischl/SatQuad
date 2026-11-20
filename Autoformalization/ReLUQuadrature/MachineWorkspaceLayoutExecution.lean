module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceLayoutMemory

/-! Composition of the fixed workspace address blocks and their real metadata stores. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_workspaceLayout_before (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (h22 : s.memory 22=1) (hb : 32≤s.memory 21) :
    machineSteps (workspaceLayoutPrefix++tail) o 15 s=some (workspaceLayoutBeforeResult s) := by
  let a := workspaceLayoutInitResult s
  let b := workspaceLayoutAdvanceResult 2 a
  let c := workspaceLayoutAdvanceResult 5 b
  let d := workspaceLayoutAdvanceResult 8 c
  have ha21 : a.memory 21=s.memory 21 := by simp [a,workspaceLayoutInitResult,MachineState.write]
  have ha22 : a.memory 22=1 := by simp [a,workspaceLayoutInitResult,MachineState.write,h22]
  have cb := workspaceLayoutAdvance_controls 2 a (by omega)
  have cc := workspaceLayoutAdvance_controls 5 b (by rw [cb.2.1]; omega)
  have hb22 : b.memory 22=1 := (cb.2.2 22 (by decide) (by decide) (by decide)).trans ha22
  have hc22 : c.memory 22=1 := (cc.2.2 22 (by decide) (by decide) (by decide)).trans hb22
  have hi := machineSteps_workspaceLayout_init tail o s hp hh
  have h1 := machineSteps_workspaceLayout_advance workspaceLayoutInit
    (workspaceLayoutAdvance++workspaceLayoutAdvance++workspaceLayoutStrideSetup++relocateProgram 15 strideFillPrefix++workspaceLayoutFinish++tail)
    2 rfl o a rfl hh ha22 (by omega)
  have h2 := machineSteps_workspaceLayout_advance (workspaceLayoutInit++workspaceLayoutAdvance)
    (workspaceLayoutAdvance++workspaceLayoutStrideSetup++relocateProgram 15 strideFillPrefix++workspaceLayoutFinish++tail)
    5 rfl o b rfl hh hb22 (by rw [cb.2.1]; omega)
  have h3 := machineSteps_workspaceLayout_advance (workspaceLayoutInit++workspaceLayoutAdvance++workspaceLayoutAdvance)
    (workspaceLayoutStrideSetup++relocateProgram 15 strideFillPrefix++workspaceLayoutFinish++tail)
    8 rfl o c rfl hh hc22 (by rw [cc.2.1,cb.2.1]; omega)
  have h4 := machineSteps_workspaceLayout_strideSetup
    (workspaceLayoutInit++workspaceLayoutAdvance++workspaceLayoutAdvance++workspaceLayoutAdvance)
    (relocateProgram 15 strideFillPrefix++workspaceLayoutFinish++tail) rfl o d rfl hh
  have e1 : machineSteps (workspaceLayoutPrefix++tail) o 3 a=some b := by
    simpa only [workspaceLayoutPrefix,workspaceLayoutBeforeStride,List.append_assoc] using h1
  have e2 : machineSteps (workspaceLayoutPrefix++tail) o 3 b=some c := by
    simpa only [workspaceLayoutPrefix,workspaceLayoutBeforeStride,List.append_assoc] using h2
  have e3 : machineSteps (workspaceLayoutPrefix++tail) o 3 c=some d := by
    simpa only [workspaceLayoutPrefix,workspaceLayoutBeforeStride,List.append_assoc] using h3
  have e4 : machineSteps (workspaceLayoutPrefix++tail) o 4 d=some (workspaceLayoutBeforeResult s) := by
    simpa only [workspaceLayoutPrefix,workspaceLayoutBeforeStride,List.append_assoc,workspaceLayoutBeforeResult,d,c,b,a] using h4
  rw [show 15=2+(3+(3+(3+4))) from rfl,machineSteps_add,hi,Option.bind_some,
    machineSteps_add,e1,Option.bind_some,machineSteps_add,e2,Option.bind_some,
    machineSteps_add,e3,Option.bind_some]
  exact e4

def workspaceLayoutFinishResult (s : MachineState) : MachineState :=
  workspaceLayoutControlsResult (workspaceLayoutStoreResult 28
    (workspaceLayoutGateSetupResult (workspaceLayoutMagnitudeResult
      (workspaceLayoutStoreResult 23 (workspaceLayoutCursorResult s)))))

theorem machineSteps_workspaceLayout_finish (pre tail : Program) (hlen : pre.length=22)
    (o : Oracle) (s : MachineState) (hp : s.pc=22) (hh : s.halted=false)
    (h22 : s.memory 22=1) (hb : 32≤s.memory 5) :
    machineSteps (pre++workspaceLayoutFinish++tail) o 12 s=some (workspaceLayoutFinishResult s) := by
  let a := workspaceLayoutCursorResult s
  let b := workspaceLayoutStoreResult 23 a
  let c := workspaceLayoutMagnitudeResult b
  let d := workspaceLayoutGateSetupResult c
  let e := workspaceLayoutStoreResult 28 d
  have ha21 : a.memory 21=s.memory 5 := by simp [a,workspaceLayoutCursorResult,MachineState.write]
  have ha22 : a.memory 22=1 := by simp [a,workspaceLayoutCursorResult,MachineState.write,h22]
  have hb21 : b.memory 21=s.memory 5+1 := by simp [b,workspaceLayoutStoreResult,MachineState.write,ha21]
  have hb22 : b.memory 22=1 := by
    simp [b,workspaceLayoutStoreResult,MachineState.write,ha21,ha22,show (22:ℕ)≠s.memory 5 by omega]
  have hd21 : d.memory 21=s.memory 5+1 := by
    simp [d,c,workspaceLayoutGateSetupResult,workspaceLayoutMagnitudeResult,MachineState.write,hb21]
  have hd22 : d.memory 22=1 := by
    simp [d,c,workspaceLayoutGateSetupResult,workspaceLayoutMagnitudeResult,MachineState.write,hb22]
  have h1 := machineSteps_workspaceLayout_cursor pre
    (workspaceLayoutStore++[.copy 30 6]++workspaceLayoutGateSetup++workspaceLayoutStore++workspaceLayoutControls++tail)
    hlen o s hp hh
  have h2 := machineSteps_workspaceLayout_store (pre++[.copy 21 5])
    ([.copy 30 6]++workspaceLayoutGateSetup++workspaceLayoutStore++workspaceLayoutControls++tail)
    23 (by simp [hlen]) o a rfl hh ha22 (by omega)
  have h3 := machineSteps_workspaceLayout_magnitude (pre++[.copy 21 5]++workspaceLayoutStore)
    (workspaceLayoutGateSetup++workspaceLayoutStore++workspaceLayoutControls++tail)
    (by simp [hlen,workspaceLayoutStore]) o b rfl hh
  have h4 := machineSteps_workspaceLayout_gateSetup (pre++[.copy 21 5]++workspaceLayoutStore++[.copy 30 6])
    (workspaceLayoutStore++workspaceLayoutControls++tail) (by simp [hlen,workspaceLayoutStore]) o c rfl hh
    (by simp [c,workspaceLayoutMagnitudeResult,MachineState.write,hb22])
  have h5 := machineSteps_workspaceLayout_store
    (pre++[.copy 21 5]++workspaceLayoutStore++[.copy 30 6]++workspaceLayoutGateSetup)
    (workspaceLayoutControls++tail) 28 (by simp [hlen,workspaceLayoutStore,workspaceLayoutGateSetup])
    o d rfl hh hd22 (by omega)
  have h6 := machineSteps_workspaceLayout_controls
    (pre++[.copy 21 5]++workspaceLayoutStore++[.copy 30 6]++workspaceLayoutGateSetup++workspaceLayoutStore)
    tail (by simp [hlen,workspaceLayoutStore,workspaceLayoutGateSetup]) o e rfl hh
  have e1 : machineSteps (pre++workspaceLayoutFinish++tail) o 1 s=some a := by
    simpa only [workspaceLayoutFinish,workspaceLayoutStore,workspaceLayoutGateSetup,workspaceLayoutControls,
      List.append_assoc,List.cons_append,List.nil_append] using h1
  have e2 : machineSteps (pre++workspaceLayoutFinish++tail) o 2 a=some b := by
    simpa only [workspaceLayoutFinish,workspaceLayoutStore,workspaceLayoutGateSetup,workspaceLayoutControls,
      List.append_assoc,List.cons_append,List.nil_append] using h2
  have e3 : machineSteps (pre++workspaceLayoutFinish++tail) o 1 b=some c := by
    simpa only [workspaceLayoutFinish,workspaceLayoutStore,workspaceLayoutGateSetup,workspaceLayoutControls,
      List.append_assoc,List.cons_append,List.nil_append] using h3
  have e4 : machineSteps (pre++workspaceLayoutFinish++tail) o 2 c=some d := by
    simpa only [workspaceLayoutFinish,workspaceLayoutStore,workspaceLayoutGateSetup,workspaceLayoutControls,
      List.append_assoc,List.cons_append,List.nil_append] using h4
  have e5 : machineSteps (pre++workspaceLayoutFinish++tail) o 2 d=some e := by
    simpa only [workspaceLayoutFinish,workspaceLayoutStore,workspaceLayoutGateSetup,workspaceLayoutControls,
      List.append_assoc,List.cons_append,List.nil_append] using h5
  have e6 : machineSteps (pre++workspaceLayoutFinish++tail) o 4 e=some (workspaceLayoutFinishResult s) := by
    simpa only [workspaceLayoutFinish,workspaceLayoutStore,workspaceLayoutGateSetup,workspaceLayoutControls,
      List.append_assoc,List.cons_append,List.nil_append,workspaceLayoutFinishResult,e,d,c,b,a] using h6
  rw [show 12=1+(2+(1+(2+(2+4)))) from rfl,machineSteps_add,e1,Option.bind_some,
    machineSteps_add,e2,Option.bind_some,machineSteps_add,e3,Option.bind_some,
    machineSteps_add,e4,Option.bind_some,machineSteps_add,e5,Option.bind_some]
  exact e6

end Autoformalization.ReLUQuadrature
