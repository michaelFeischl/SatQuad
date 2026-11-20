module

public import Autoformalization.ReLUQuadrature.MachineAppendGate
public import Autoformalization.ReLUQuadrature.MachineBlockExecution
public import Autoformalization.ReLUQuadrature.MachineFill
public import Autoformalization.ReLUQuadrature.ConstantGateRecords
public import Autoformalization.ReLUQuadrature.OneBits

/-! Actual setup, shared constant gates and guarded final-cell update for the source word one. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def constOneInitInstructions : Program :=
  [.literal 14 1, .literal 9 0, .literal 10 0, .literal 11 0, .copy 16 4, .copy 17 8, .copy 6 8]
def constOneTrueInstructions : Program := [.literal 10 1, .copy 18 8]
def constOneFinishInstructions : Program := [.branchZero 16 4, .sub 5 5 7, .store 5 18, .add 5 5 7]
def constOneMachinePrefix : Program :=
  constOneInitInstructions ++ relocateProgram 7 appendGatePrefix ++ constOneTrueInstructions ++
    relocateProgram 16 appendGatePrefix ++ relocateProgram 23 fillPrefix ++
    relocateProgram 29 constOneFinishInstructions

theorem constOneMachinePrefix_length : constOneMachinePrefix.length = 33 := by decide

def constOneInitResult (s : MachineState) : MachineState :=
  { ((((((s.write 14 1).write 9 0).write 10 0).write 11 0).write 16 (s.memory 4)).write 17
      (s.memory 8)).write 6 (s.memory 8) with
    pc := 7, elapsed := s.elapsed+90+wordLength (s.memory 4)+2*wordLength (s.memory 8) }

theorem machineSteps_constOne_init (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (constOneInitInstructions++tail) oracle 7 s = some (constOneInitResult s) := by
  simp [constOneInitInstructions, constOneInitResult, machineSteps, machineStep,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

def constOneTrueResult (s : MachineState) : MachineState :=
  { (s.write 10 1).write 18 (s.memory 8) with pc := 2, elapsed := s.elapsed+23+wordLength (s.memory 8) }

theorem machineSteps_constOne_true (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (constOneTrueInstructions++tail) oracle 2 s = some (constOneTrueResult s) := by
  simp [constOneTrueInstructions, constOneTrueResult, machineSteps, machineStep,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

def constOneFinishCost (s : MachineState) : ℕ :=
  57+wordLength (s.memory 16)+wordLength (s.memory 5)+2*wordLength (s.memory 5-1)+wordLength (s.memory 18)
def constOneFinishResult (s : MachineState) : MachineState :=
  {s.write (s.memory 5-1) (s.memory 18) with pc := 4, elapsed := s.elapsed+constOneFinishCost s}

theorem machineSteps_constOne_finish_zero (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) (hz : s.memory 16 = 0) :
    machineSteps (constOneFinishInstructions++tail) oracle 1 s =
      some {s with pc := 4, elapsed := s.elapsed+13} := by
  simp [constOneFinishInstructions, machineSteps, machineStep, hpc, hh, hz,
    instructionCost, Instruction.immediates, wordLength]

theorem machineSteps_constOne_finish_pos (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) (hz : s.memory 16 ≠ 0)
    (hp : 33 ≤ s.memory 5) (hone : s.memory 7 = 1) :
    machineSteps (constOneFinishInstructions++tail) oracle 4 s = some (constOneFinishResult s) := by
  have h5 : (5 : ℕ) ≠ s.memory 5-1 := by omega
  have h7 : (7 : ℕ) ≠ s.memory 5-1 := by omega
  have hcancel : s.memory 5-1+1=s.memory 5 := by omega
  simp [constOneFinishInstructions, constOneFinishResult, constOneFinishCost,
    machineSteps, machineStep, hpc, hh, hz, hone, MachineState.write,
    instructionCost, Instruction.immediates, wordLength, h5, h7, hcancel]
  constructor
  · funext a
    by_cases ha : a=5
    · subst a; simp [h5]
    · simp [ha]
  · omega

theorem constOneFinishCost_le (s : MachineState) (cap : ℕ)
    (hc : s.memory 16 ≤ cap) (hp : s.memory 5 ≤ cap) (hv : s.memory 18 ≤ cap) :
    constOneFinishCost s ≤ 62*wordLength cap := by
  have h1 := wordLength_mono hc
  have h2 := wordLength_mono hp
  have h3 := wordLength_mono (show s.memory 5-1 ≤ cap by omega)
  have h4 := wordLength_mono hv
  have hw := wordLength_pos cap
  unfold constOneFinishCost
  omega

/-- The zero-width branch skips the store; positive widths patch exactly the last table cell. -/
theorem machineSteps_constOne_finish (tail : Program) (oracle : Oracle) (s : MachineState)
    (B O n cap : ℕ) (hpc : s.pc=0) (hh : s.halted=false)
    (hB : s.memory 16=B) (hptr : s.memory 5=O+B) (hv : s.memory 18=n+1)
    (hone : s.memory 7=1) (hO : 32 ≤ O) (hcap : O+B ≤ cap) (hn : n+1 ≤ cap) :
    ∃ r, machineSteps (constOneFinishInstructions++tail) oracle (if B=0 then 1 else 4) s=some r ∧
      r.pc=4 ∧ r.halted=false ∧
      (∀ a, r.memory a=if B≠0 ∧ a=O+B-1 then n+1 else s.memory a) ∧
      r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
      r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev ∧
      r.elapsed ≤ s.elapsed+62*wordLength cap := by
  by_cases hz : B=0
  · have hs := machineSteps_constOne_finish_zero tail oracle s hpc hh (hB.trans hz)
    refine ⟨{s with pc:=4,elapsed:=s.elapsed+13}, ?_, rfl, hh, ?_, rfl,rfl,rfl,rfl,rfl,?_⟩
    · simpa only [hz,↓reduceIte] using hs
    · intro a; simp [hz]
    · have hw := wordLength_pos cap
      change s.elapsed+13 ≤ _
      omega
  · have hs := machineSteps_constOne_finish_pos tail oracle s hpc hh (by rw [hB]; exact hz)
      (by rw [hptr]; omega) hone
    refine ⟨constOneFinishResult s, ?_, rfl, hh, ?_, rfl,rfl,rfl,rfl,rfl,?_⟩
    · simpa only [hz,↓reduceIte] using hs
    · intro a
      simp [constOneFinishResult,MachineState.write,hptr,hv,hz]
    · have hc := constOneFinishCost_le s cap (by rw [hB]; omega) (by rw [hptr]; exact hcap) (by rw [hv]; exact hn)
      change s.elapsed+constOneFinishCost s ≤ _
      omega

/-- Successful local blocks embed in this literal program with their actual relocation charge. -/
theorem constOne_embed (tail : Program) (oracle : Oracle) (pre block post : Program)
    (offset steps : ℕ) (hlen : pre.length=offset)
    (hprogram : constOneMachinePrefix++tail=pre++relocateProgram offset block++post)
    (s t : MachineState) (hpc : s.pc=offset)
    (hrun : machineSteps block oracle steps {s with pc := 0}=some t) :
    ∃ elapsed, machineSteps (constOneMachinePrefix++tail) oracle steps s=some (t.relocate offset elapsed) ∧
      elapsed ≤ t.elapsed+steps*(3*wordLength offset) := by
  obtain ⟨elapsed, he, hc⟩ := machineSteps_relocate pre block post offset hlen oracle steps
    {s with pc := 0} t hrun s.elapsed
  have entry : ({s with pc := 0} : MachineState).relocate offset s.elapsed=s := by
    change {s with pc := offset}=s
    rw [← hpc]
  rw [entry, ← hprogram] at he
  refine ⟨elapsed, he, ?_⟩
  change elapsed+s.elapsed ≤ s.elapsed+t.elapsed+steps*(3*wordLength offset) at hc
  omega

end Autoformalization.ReLUQuadrature
