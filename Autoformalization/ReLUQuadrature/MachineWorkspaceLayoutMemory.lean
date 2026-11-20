module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceLayoutSteps

/-! Exact intermediate RAM frames of the literal workspace address generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def workspaceLayoutBeforeResult (s : MachineState) : MachineState :=
  workspaceLayoutStrideSetupResult (workspaceLayoutAdvanceResult 8
    (workspaceLayoutAdvanceResult 5 (workspaceLayoutAdvanceResult 2 (workspaceLayoutInitResult s))))

def workspaceLayoutBeforeScratch : List ℕ := [4,5,6,21,23]

theorem workspaceLayoutInit_memory (s : MachineState) (a : ℕ) (ha : a≠6) :
    (workspaceLayoutInitResult s).memory a=s.memory a := by
  simp [workspaceLayoutInitResult,MachineState.write,ha]

theorem workspaceLayoutAdvance_memory (pc : ℕ) (s : MachineState) (a : ℕ)
    (h6 : a≠6) (h21 : a≠21) :
    (workspaceLayoutAdvanceResult pc s).memory a=
      if a=s.memory 21 then s.memory 6 else s.memory a := by
  simp [workspaceLayoutAdvanceResult,MachineState.write,h6,h21]

theorem workspaceLayoutAdvance_controls (pc : ℕ) (s : MachineState) (hb : 32≤s.memory 21) :
    let r := workspaceLayoutAdvanceResult pc s
    r.memory 6=s.memory 6+s.memory 19 ∧ r.memory 21=s.memory 21+1 ∧
    (∀ a, a<32 → a≠6 → a≠21 → r.memory a=s.memory a) := by
  refine ⟨by simp [workspaceLayoutAdvanceResult,MachineState.write],
    by simp [workspaceLayoutAdvanceResult,MachineState.write],?_⟩
  intro a ha h6 h21
  rw [workspaceLayoutAdvance_memory _ _ _ h6 h21,ite_eq_right (by omega)]

theorem workspaceLayoutBefore_controls (s : MachineState) (E w B : ℕ)
    (hE : 32≤E) (h31 : s.memory 31=E) (h21 : s.memory 21=E+8)
    (h19 : s.memory 19=w*B) (h20 : s.memory 20=B) :
    let r := workspaceLayoutBeforeResult s
    r.pc=15 ∧ r.halted=s.halted ∧ r.memory 4=8 ∧ r.memory 5=E+11 ∧
    r.memory 6=E+64+3*(w*B)+B ∧ r.memory 21=E+11 ∧
    r.memory 23=E+64+3*(w*B)+B ∧
    (∀ a, a<32 → a∉workspaceLayoutBeforeScratch → r.memory a=s.memory a) := by
  have hne (a : ℕ) (ha : a<32) : a≠E+8 ∧ a≠E+9 ∧ a≠E+10 := by omega
  simp only [workspaceLayoutBeforeResult,workspaceLayoutStrideSetupResult,
    workspaceLayoutAdvanceResult,workspaceLayoutInitResult,MachineState.write]
  simp only [Nat.reduceEqDiff,↓reduceIte,h31,h21,h19,h20,Nat.add_assoc,Nat.reduceAdd,
    (hne 19 (by decide)).1,(hne 19 (by decide)).2.1,
    (hne 20 (by decide)).1,(hne 20 (by decide)).2.1,(hne 20 (by decide)).2.2]
  simp only [true_and]
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · intro a ha hs
    simp only [workspaceLayoutBeforeScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
    simp only [hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2,(hne a ha).1,
      (hne a ha).2.1,(hne a ha).2.2,↓reduceIte]

theorem workspaceLayoutBefore_heap (s : MachineState) (E w B a : ℕ)
    (ha : 32≤a) (hE : 32≤E) (h31 : s.memory 31=E) (h21 : s.memory 21=E+8)
    (h19 : s.memory 19=w*B) :
    (workspaceLayoutBeforeResult s).memory a=
      storeWordsMemory s.memory (E+8) [E+64,E+64+w*B,E+64+2*(w*B)] a := by
  have hne (i : ℕ) (hi : i<32) : i≠E+8 ∧ i≠E+9 ∧ i≠E+10 := by omega
  simp only [workspaceLayoutBeforeResult,workspaceLayoutStrideSetupResult,workspaceLayoutAdvanceResult,
    workspaceLayoutInitResult,MachineState.write,storeWordsMemory]
  simp only [Nat.reduceEqDiff,↓reduceIte,h31,h21,h19,Nat.add_assoc,Nat.reduceAdd,
    (hne 19 (by decide)).1,
    show a≠4 by omega,show a≠5 by omega,show a≠6 by omega,show a≠21 by omega,show a≠23 by omega]
  congr 2
  omega

end Autoformalization.ReLUQuadrature
