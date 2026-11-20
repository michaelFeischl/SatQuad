module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceLayoutExecution

/-! Full heap and low-control observations after the final workspace address stores. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def workspaceLayoutFinishScratch : List ℕ := [5,6,8,12,21,30]

theorem workspaceLayoutFinish_controls (s : MachineState) (H : ℕ) (hH : 32≤H)
    (h5 : s.memory 5=H) :
    let r := workspaceLayoutFinishResult s
    r.pc=34 ∧ r.halted=s.halted ∧ r.memory 21=H+2 ∧
    r.memory 6=s.memory 6+s.memory 2+1 ∧ r.memory 12=s.memory 6+s.memory 2+1 ∧
    r.memory 30=s.memory 6 ∧ r.memory 5=s.memory 31+64 ∧ r.memory 8=s.memory 0 ∧
    (∀ a, a<32 → a∉workspaceLayoutFinishScratch → r.memory a=s.memory a) := by
  have hne (a : ℕ) (ha : a<32) : a≠H ∧ a≠H+1 := by omega
  simp only [workspaceLayoutFinishResult,workspaceLayoutControlsResult,workspaceLayoutStoreResult,
    workspaceLayoutGateSetupResult,workspaceLayoutMagnitudeResult,workspaceLayoutCursorResult,MachineState.write]
  simp only [Nat.reduceEqDiff,↓reduceIte,h5,Nat.add_assoc,Nat.reduceAdd,
    (hne 2 (by decide)).1,(hne 6 (by decide)).1,
    (hne 31 (by decide)).1,(hne 31 (by decide)).2,
    (hne 0 (by decide)).1,(hne 0 (by decide)).2,show H≠29 by omega,ite_self,true_and]
  intro a ha hs
  simp only [workspaceLayoutFinishScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  simp only [hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2,
    (hne a ha).1,(hne a ha).2,↓reduceIte]

theorem workspaceLayoutFinish_heap (s : MachineState) (H a : ℕ) (hH : 32≤H)
    (h5 : s.memory 5=H) (ha : 32≤a) :
    (workspaceLayoutFinishResult s).memory a=
      storeWordsMemory s.memory H [s.memory 6,s.memory 6+s.memory 2+1] a := by
  have hne (i : ℕ) (hi : i<32) : i≠H ∧ i≠H+1 := by omega
  simp only [workspaceLayoutFinishResult,workspaceLayoutControlsResult,workspaceLayoutStoreResult,
    workspaceLayoutGateSetupResult,workspaceLayoutMagnitudeResult,workspaceLayoutCursorResult,MachineState.write,storeWordsMemory]
  simp only [Nat.reduceEqDiff,↓reduceIte,h5,Nat.add_assoc,
    (hne 2 (by decide)).1,(hne 6 (by decide)).1,
    show a≠5 by omega,show a≠6 by omega,show a≠8 by omega,show a≠12 by omega,
    show a≠21 by omega,show a≠30 by omega]

theorem workspaceLayoutFinish_streams (s : MachineState) :
    let r := workspaceLayoutFinishResult s
    r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
    r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem workspaceLayoutBefore_streams (s : MachineState) :
    let r := workspaceLayoutBeforeResult s
    r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
    r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Autoformalization.ReLUQuadrature
