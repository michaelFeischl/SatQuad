module

public import Autoformalization.ReLUQuadrature.Semantics.MachineRun
public import Autoformalization.ReLUQuadrature.BinaryEncoding

import Init.Omega

/-! Exact finite execution and a concrete canonical-word transfer program. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Execute exactly n actual instructions; unlike machineRunFrom, zero steps returns any state. -/
def machineSteps (program : Program) (oracle : Oracle) : ℕ → MachineState → Option MachineState
  | 0, s => some s
  | n + 1, s => (machineStep program oracle s).bind (machineSteps program oracle n)

theorem machineSteps_add (program : Program) (oracle : Oracle) (n m : ℕ) (s : MachineState) :
    machineSteps program oracle (n + m) s =
      (machineSteps program oracle n s).bind (machineSteps program oracle m) := by
  induction n generalizing s with
  | zero => simp only [Nat.zero_add, machineSteps, Option.bind_some]
  | succ n ih =>
    simp only [Nat.succ_add, machineSteps]
    cases hs : machineStep program oracle s with
    | none => rfl
    | some next => exact ih next

theorem machineRunFrom_of_halted (program : Program) (oracle : Oracle) (fuel : ℕ)
    (s : MachineState) (hs : s.halted = true) :
    machineRunFrom program oracle fuel s = some s := by
  cases fuel <;> simp only [machineRunFrom, hs, ite_true]

/-- Every successful bounded run is halted, including a zero-fuel run. -/
theorem machineRunFrom_success_halted (program : Program) (oracle : Oracle)
    (fuel : ℕ) (s t : MachineState) (h : machineRunFrom program oracle fuel s = some t) :
    t.halted = true := by
  induction fuel generalizing s with
  | zero =>
    cases hs : s.halted
    · simp only [machineRunFrom, hs, Bool.false_eq_true, ite_false, reduceCtorEq] at h
    · simp only [machineRunFrom, hs, ite_true, Option.some.injEq] at h
      exact h ▸ hs
  | succ fuel ih =>
    cases hs : s.halted
    · simp only [machineRunFrom, hs, Bool.false_eq_true, ite_false] at h
      cases hstep : machineStep program oracle s with
      | none => simp only [hstep] at h; cases h
      | some next => simp only [hstep] at h; exact ih next h
    · rw [machineRunFrom_of_halted program oracle _ s hs] at h
      exact Option.some.inj h ▸ hs

/-- Exact execution ending in a halted state is accepted by bounded execution. -/
theorem machineRunFrom_of_steps (program : Program) (oracle : Oracle) (n : ℕ)
    (s t : MachineState) (h : machineSteps program oracle n s = some t)
    (ht : t.halted = true) : machineRunFrom program oracle n s = some t := by
  induction n generalizing s with
  | zero =>
    have hst : s = t := Option.some.inj h
    subst s
    exact machineRunFrom_of_halted program oracle 0 t ht
  | succ n ih =>
    cases hs : s.halted
    · simp only [machineRunFrom, hs, Bool.false_eq_true, ite_false]
      cases hstep : machineStep program oracle s with
      | none => simp only [machineSteps, hstep, Option.bind_none, reduceCtorEq] at h
      | some next =>
        simp only [machineSteps, hstep, Option.bind_some] at h
        exact ih next h
    · have hstep : machineStep program oracle s = none := by
        simp only [machineStep, hs, ite_true]
      simp only [machineSteps, hstep, Option.bind_none, reduceCtorEq] at h

/-- Extra fuel preserves a successful run and its exact returned state. -/
theorem machineRunFrom_add_fuel (program : Program) (oracle : Oracle) (fuel extra : ℕ)
    (s t : MachineState) (h : machineRunFrom program oracle fuel s = some t) :
    machineRunFrom program oracle (fuel + extra) s = some t := by
  induction fuel generalizing s with
  | zero =>
    cases hs : s.halted
    · simp only [machineRunFrom, hs, Bool.false_eq_true, ite_false, reduceCtorEq] at h
    · rw [machineRunFrom_of_halted program oracle 0 s hs] at h
      have hst := Option.some.inj h
      subst s
      simpa only [Nat.zero_add] using machineRunFrom_of_halted program oracle extra t hs
  | succ fuel ih =>
    cases hs : s.halted
    · simp only [machineRunFrom, hs, Bool.false_eq_true, ite_false] at h
      rw [Nat.succ_add]
      simp only [machineRunFrom, hs, Bool.false_eq_true, ite_false]
      cases hstep : machineStep program oracle s with
      | none => simp only [hstep] at h; cases h
      | some next => simp only [hstep] at h; exact ih next h
    · rw [machineRunFrom_of_halted program oracle _ s hs] at h ⊢
      exact h

theorem machineRunFrom_mono_fuel (program : Program) (oracle : Oracle) (fuel fuel' : ℕ)
    (hle : fuel ≤ fuel') (s t : MachineState)
    (h : machineRunFrom program oracle fuel s = some t) :
    machineRunFrom program oracle fuel' s = some t := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact machineRunFrom_add_fuel program oracle fuel extra s t h

/-- A fixed three-instruction program: decode one natural, emit it, then halt. -/
def wordRoundTripProgram : Program := [.readNatInput 0, .writeNatOutput 0, .halt]

/-- The complete expected state, including the cost derived from the three instructions. -/
def wordRoundTripState (n : ℕ) (rest : List Bool) : MachineState where
  pc := 3
  memory := fun a => if a = 0 then n else 0
  input := rest
  answer := []
  outputRev := (encodeNat n).reverse
  queryRev := []
  queriesRev := []
  elapsed := 6 * n.bits.length + 2 * wordLength n + 17
  halted := true

/-- The fixed program executes exactly three real instructions on every encoded natural. -/
theorem machineSteps_wordRoundTrip (oracle : Oracle) (n : ℕ) (rest : List Bool) :
    machineSteps wordRoundTripProgram oracle 3 (initialState (encodeNat n ++ rest)) =
      some (wordRoundTripState n rest) := by
  simp [machineSteps, machineStep, wordRoundTripProgram, initialState,
    MachineState.write, instructionCost, Instruction.immediates, machineReadCost,
    wordRoundTripState, wordLength]
  omega

/-- The complete successful run, with the suffix preserved and all observations fixed. -/
theorem machineRun_wordRoundTrip (oracle : Oracle) (n : ℕ) (rest : List Bool) :
    machineRun wordRoundTripProgram oracle 3 (encodeNat n ++ rest) =
      some (wordRoundTripState n rest) :=
  machineRunFrom_of_steps wordRoundTripProgram oracle 3 _ _
    (machineSteps_wordRoundTrip oracle n rest) rfl

/-- The actual emitted bitstream is the original canonical encoding. -/
theorem machineRun_wordRoundTrip_output (oracle : Oracle) (n : ℕ) (rest : List Bool) :
    (machineRun wordRoundTripProgram oracle 3 (encodeNat n ++ rest)).map
      MachineState.outputBits = some (encodeNat n) := by
  rw [machineRun_wordRoundTrip]
  simp only [Option.map_some, MachineState.outputBits, wordRoundTripState, List.reverse_reverse]

/-- The execution does not issue an oracle query. -/
theorem machineRun_wordRoundTrip_queries (oracle : Oracle) (n : ℕ) (rest : List Bool) :
    (machineRun wordRoundTripProgram oracle 3 (encodeNat n ++ rest)).map
      MachineState.queries = some [] := by
  rw [machineRun_wordRoundTrip]
  rfl

/-- Word transfer, logarithmic addressing, and halting all contribute to this actual cost. -/
theorem machineRun_wordRoundTrip_elapsed (oracle : Oracle) (n : ℕ) (rest : List Bool) :
    (machineRun wordRoundTripProgram oracle 3 (encodeNat n ++ rest)).map
      MachineState.elapsed = some (6 * n.bits.length + 2 * wordLength n + 17) := by
  rw [machineRun_wordRoundTrip]
  rfl

end Autoformalization.ReLUQuadrature
