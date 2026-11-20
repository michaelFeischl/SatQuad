module

public import Autoformalization.ReLUQuadrature.MachineRelocationBounds

/-! Finite execution of relocated instruction blocks with actual accumulated costs. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem machineStep_elapsed_eq (program : Program) (oracle : Oracle)
    (s t : MachineState) (i : Instruction) (hi : program[s.pc]? = some i)
    (h : machineStep program oracle s = some t) :
    t.elapsed = s.elapsed + instructionCost oracle i s := by
  cases hs : s.halted
  · cases i <;> simp only [machineStep, hs, Bool.false_eq_true, ↓reduceIte,
      hi, MachineState.write] at h
    all_goals try { cases h; rfl }
    case readInput dst target => cases hr : s.input <;> simp only [hr] at h <;> cases h <;> rfl
    case readAnswer dst target => cases hr : s.answer <;> simp only [hr] at h <;> cases h <;> rfl
    case readNatInput dst =>
      cases hr : readMachineWord s.input with
      | none => simp [hr] at h
      | some result => rcases result with ⟨v, rest, used⟩; simp [hr] at h; cases h; rfl
    case readNatAnswer dst =>
      cases hr : readMachineWord s.answer with
      | none => simp [hr] at h
      | some result => rcases result with ⟨v, rest, used⟩; simp [hr] at h; cases h; rfl
  · simp only [machineStep, hs, ↓reduceIte, reduceCtorEq] at h

/-- Successful local execution embeds in a larger program; success ensures every fetch is in the block.
The elapsed-time bound includes the extra addressing cost of the relocated instructions. -/
theorem machineSteps_relocate (pre block suffix : Program) (offset : ℕ)
    (hp : pre.length = offset) (oracle : Oracle) (n : ℕ) (s t : MachineState)
    (h : machineSteps block oracle n s = some t)
    (elapsed : ℕ) :
    ∃ finalElapsed : ℕ,
      machineSteps (pre ++ relocateProgram offset block ++ suffix) oracle n
        (s.relocate offset elapsed) = some (t.relocate offset finalElapsed) ∧
      finalElapsed + s.elapsed ≤ elapsed + t.elapsed + n * (3 * wordLength offset) := by
  induction n generalizing s elapsed with
  | zero =>
    have hst : s = t := Option.some.inj h
    subst s
    exact ⟨elapsed, rfl, by omega⟩
  | succ n ih =>
    cases hu : machineStep block oracle s with
    | none => simp only [machineSteps, hu, Option.bind_none, reduceCtorEq] at h
    | some u =>
      have hfetch : ∃ i : Instruction, block[s.pc]? = some i := by
        cases hi : block[s.pc]? with
        | none =>
          have hn : machineStep block oracle s = none := by simp [machineStep, hi]
          rw [hn] at hu
          contradiction
        | some i => exact ⟨i, rfl⟩
      obtain ⟨i, hi⟩ := hfetch
      have huTime := machineStep_elapsed_eq block oracle s u i hi hu
      have huRun : machineSteps block oracle n u = some t := by
        simpa only [machineSteps, hu, Option.bind_some] using h
      let nextElapsed := elapsed + instructionCost oracle (i.relocate offset) (s.relocate offset elapsed)
      obtain ⟨e, he, hc⟩ := ih u huRun nextElapsed
      refine ⟨e, ?_, ?_⟩
      · rw [machineSteps, machineStep_relocate pre block suffix offset elapsed hp oracle s i hi,
          hu, Option.map_some, Option.bind_some]
        exact he
      · have hb := instructionCost_relocate_le oracle i s offset elapsed
        dsimp only [nextElapsed] at hc
        rw [Nat.succ_mul]
        omega

end Autoformalization.ReLUQuadrature
