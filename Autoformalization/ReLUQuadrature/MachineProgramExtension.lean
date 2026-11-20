module

public import Autoformalization.ReLUQuadrature.MachineExecution

/-! Appending arbitrary continuations preserves every already successful finite prefix run. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- A machine step depends on the program only through its current instruction fetch. -/
theorem machineStep_eq_of_fetch_eq (program other : Program) (oracle : Oracle) (s : MachineState)
    (h : program[s.pc]? = other[s.pc]?) :
    machineStep program oracle s = machineStep other oracle s := by
  simp only [machineStep, h]

/-- Success itself guarantees a valid fetch; no caller-supplied address invariant is needed. -/
theorem machineStep_success_fetch (program : Program) (oracle : Oracle) (s t : MachineState)
    (h : machineStep program oracle s = some t) :
    ∃ i : Instruction, program[s.pc]? = some i := by
  cases hi : program[s.pc]? with
  | none =>
    have hn : machineStep program oracle s = none := by simp [machineStep, hi]
    rw [hn] at h
    contradiction
  | some i => exact ⟨i, rfl⟩

/-- An arbitrary appended suffix cannot change an already successful step, including its cost. -/
theorem machineStep_append_of_success (program tail : Program) (oracle : Oracle)
    (s t : MachineState) (h : machineStep program oracle s = some t) :
    machineStep (program ++ tail) oracle s = some t := by
  obtain ⟨i, hi⟩ := machineStep_success_fetch program oracle s t h
  have hlt : s.pc < program.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [machineStep_eq_of_fetch_eq (program ++ tail) program oracle s
    (List.getElem?_append_left hlt)]
  exact h

/-- Full state equality includes exact elapsed time and all buffers, even for unsafe continuations. -/
theorem machineSteps_append_of_success (program tail : Program) (oracle : Oracle)
    (n : ℕ) (s t : MachineState) (h : machineSteps program oracle n s = some t) :
    machineSteps (program ++ tail) oracle n s = some t := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    cases hu : machineStep program oracle s with
    | none => simp only [machineSteps, hu, Option.bind_none, reduceCtorEq] at h
    | some u =>
      have hr : machineSteps program oracle n u = some t := by
        simpa only [machineSteps, hu, Option.bind_some] using h
      rw [machineSteps, machineStep_append_of_success program tail oracle s u hu, Option.bind_some]
      exact ih u hr

end Autoformalization.ReLUQuadrature
