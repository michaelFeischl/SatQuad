module

public import Autoformalization.ReLUQuadrature.MachineCopyWordsSteps
import Mathlib.Tactic.Linarith

/-! Forward copying of actual RAM words, including safe left overlap and empty arrays. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def copyWordsStoredFrame (s : MachineState) (target : ℕ) (values : List ℕ) : MachineState :=
  {s with memory:=storeWordsMemory s.memory target values}

/-- Reads precede writes, so left overlap is safe; right overlap requires disjoint intervals. -/
theorem machineSteps_copyWords_loop (tail : Program) (o : Oracle) (frame : MachineState)
    (values : List ℕ) (source target scratch elapsed cap : ℕ)
    (hs : 32 ≤ source) (ht : 32 ≤ target)
    (hsc : source+values.length ≤ cap) (htc : target+values.length ≤ cap)
    (hval : ∀ v ∈ values, v ≤ cap)
    (hmem : ∀ i : Fin values.length, frame.memory (source+i.val)=values[i])
    (hover : target ≤ source ∨ source+values.length ≤ target) :
    ∃ finalElapsed finalScratch,
      machineSteps (copyWordsPrefix++tail) o (7*values.length+1)
        (copyWordsState frame 1 values.length source target scratch elapsed)=
      some (copyWordsState (copyWordsStoredFrame frame target values)
        8 0 (source+values.length) (target+values.length) finalScratch finalElapsed) ∧
      finalElapsed ≤ elapsed+(101+8*wordLength cap)*values.length+13 := by
  induction values generalizing frame source target scratch elapsed with
  | nil =>
    refine ⟨elapsed+13,scratch,?_,by simp⟩
    simpa [copyWordsStoredFrame,storeWordsMemory] using
      machineSteps_copyWords_zero tail o frame source target scratch elapsed
  | cons v vs ih =>
    have hhead : frame.memory source=v := by simpa using hmem ⟨0,by simp⟩
    have htail : ∀ i : Fin vs.length,
        (frame.write target v).memory (source+1+i.val)=vs[i] := by
      intro i
      have hne : source+1+i.val≠target := by
        simp only [List.length_cons] at hover
        omega
      simp only [MachineState.write,hne,↓reduceIte]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        hmem ⟨i.val+1,by simp⟩
    let nextElapsed := elapsed+101+2*wordLength (vs.length+1)+2*wordLength source+
      2*wordLength target+2*wordLength v
    obtain ⟨e,sc,hr,hc⟩ := ih (frame.write target v) (source+1) (target+1) v nextElapsed
      (by omega) (by omega) (by simp only [List.length_cons] at hsc; omega) (by simp only [List.length_cons] at htc; omega)
      (by intro w hw; exact hval w (by simp [hw])) htail
      (by rcases hover with h | h; exact Or.inl (by omega); exact Or.inr (by simp only [List.length_cons] at h; omega))
    refine ⟨e,sc,?_,?_⟩
    · rw [List.length_cons,show 7*(vs.length+1)+1=7+(7*vs.length+1) by omega,
        machineSteps_add,machineSteps_copyWords_one _ _ _ _ _ _ _ _ hs ht,Option.bind_some,hhead]
      convert hr using 1;
        simp [copyWordsStoredFrame,storeWordsMemory,MachineState.write,Nat.add_comm,Nat.add_left_comm]
    · have hv := wordLength_mono (hval v (by simp))
      have hc' := wordLength_mono (show vs.length+1 ≤ cap by simp only [List.length_cons] at hsc; omega)
      have hs' := wordLength_mono (show source ≤ cap by omega)
      have ht' := wordLength_mono (show target ≤ cap by omega)
      simp only [List.length_cons]
      dsimp only [nextElapsed] at hc
      nlinarith only [hc,hv,hc',hs',ht']

theorem copyWordsInitResult_eq (s : MachineState) (count source target : ℕ)
    (hh : s.halted=false) (h4 : s.memory 4=count) (h5 : s.memory 5=source)
    (h6 : s.memory 6=target) :
    copyWordsInitResult s=copyWordsState s 1 count source target (s.memory 9) (s.elapsed+8) := by
  simp only [copyWordsInitResult,copyWordsState,MachineState.write,hh]
  congr 1
  funext i
  by_cases h4' : i=4 <;> by_cases h5' : i=5 <;> by_cases h6' : i=6 <;>
    by_cases h7' : i=7 <;> by_cases h9' : i=9 <;> simp_all

/-- A caller supplies actual source cells and controls; the program performs every copy itself. -/
theorem machineSteps_copyWords (tail : Program) (o : Oracle) (s : MachineState)
    (values : List ℕ) (source target cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (h4 : s.memory 4=values.length) (h5 : s.memory 5=source) (h6 : s.memory 6=target)
    (hs : 32 ≤ source) (ht : 32 ≤ target)
    (hsc : source+values.length ≤ cap) (htc : target+values.length ≤ cap)
    (hval : ∀ v ∈ values, v ≤ cap)
    (hmem : ∀ i : Fin values.length, s.memory (source+i.val)=values[i])
    (hover : target ≤ source ∨ source+values.length ≤ target) :
    ∃ result,
      machineSteps (copyWordsPrefix++tail) o (7*values.length+2) s=some result ∧
      result.pc=8 ∧ result.halted=false ∧ result.memory 4=0 ∧
      result.memory 5=source+values.length ∧ result.memory 6=target+values.length ∧ result.memory 7=1 ∧
      (∀ i : Fin values.length, result.memory (target+i.val)=values[i]) ∧
      (∀ a, a≠4 → a≠5 → a≠6 → a≠7 → a≠9 →
        (a < target ∨ target+values.length ≤ a) → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+200*(values.length+1)*wordLength cap := by
  obtain ⟨e,sc,hr,hc⟩ := machineSteps_copyWords_loop tail o s values source target (s.memory 9)
    (s.elapsed+8) cap hs ht hsc htc hval hmem hover
  have hi := machineSteps_copyWords_init tail o s hp hh
  rw [copyWordsInitResult_eq s values.length source target hh h4 h5 h6] at hi
  let result := copyWordsState (copyWordsStoredFrame s target values) 8 0
    (source+values.length) (target+values.length) sc e
  refine ⟨result,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · rw [show 7*values.length+2=1+(7*values.length+1) by omega,machineSteps_add,hi,Option.bind_some]
    exact hr
  · intro i
    change (copyWordsState _ _ _ _ _ _ _).memory (target+i.val)=_
    simp only [copyWordsState,show target+i.val≠4 by omega,show target+i.val≠5 by omega,
      show target+i.val≠6 by omega,show target+i.val≠7 by omega,show target+i.val≠9 by omega,
      ↓reduceIte,copyWordsStoredFrame]
    exact storeWordsMemory_get s.memory target values i
  · intro a h4' h5' h6' h7' h9' hout
    change (copyWordsState _ _ _ _ _ _ _).memory a=_
    simp only [copyWordsState,h4',h5',h6',h7',h9',↓reduceIte,copyWordsStoredFrame]
    exact storeWordsMemory_outside s.memory target values a hout
  · have hw := wordLength_pos cap
    change e≤_
    nlinarith only [hc,hw]

end Autoformalization.ReLUQuadrature
