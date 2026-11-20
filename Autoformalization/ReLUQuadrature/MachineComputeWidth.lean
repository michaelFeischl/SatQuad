module

public import Autoformalization.ReLUQuadrature.MachineComputeWidthSteps
public import Autoformalization.ReLUQuadrature.Semantics.NetworkB

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual source bit-budget computation from parsed RAM, with restored problem headers. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The source width exponent is read from the actual maximum-width cell14. -/
def computeWidthLog (frame : MachineState) : ℕ := Nat.clog 2 (frame.memory 14 + 1)

def computeWidthLogDone (frame : MachineState) (elapsed : ℕ) : MachineState :=
  { bitLengthState (computeWidthSaved frame) 0 (computeWidthLog frame) elapsed with pc := 11 }

theorem computeWidth_clog_decomposition (tail : Program) :
    computeWidthPrefix ++ tail = computeWidthPrefix.take 7 ++ relocateProgram 7 bitLengthInstructions ++
      (computeWidthPrefix.drop 11 ++ tail) := rfl

/-- Actual embedded logarithm execution, including its changed instruction-address costs. -/
theorem machineSteps_computeWidth_clog (tail : Program) (oracle : Oracle) (frame : MachineState) :
    ∃ elapsed,
      machineSteps (computeWidthPrefix ++ tail) oracle (4 * computeWidthLog frame + 1)
        (computeWidthClogInput frame) = some (computeWidthLogDone frame elapsed) ∧
      elapsed ≤ frame.elapsed + computeWidthSaveCost frame + 39 + wordLength (frame.memory 14) +
        118 * wordLength (frame.memory 14) ^ 2 + 9 * (4 * computeWidthLog frame + 1) := by
  let start := frame.elapsed + computeWidthSaveCost frame + 39 + wordLength (frame.memory 14)
  let localFrame := { computeWidthSaved frame with elapsed := start }
  obtain ⟨e, he, hc⟩ := machineSteps_clog_succ [] oracle localFrame (frame.memory 14)
  simp only [List.append_nil] at he
  obtain ⟨finalElapsed, hrun, htime⟩ := machineSteps_relocate (computeWidthPrefix.take 7)
    bitLengthInstructions (computeWidthPrefix.drop 11 ++ tail) 7 rfl oracle _ _ _ he start
  refine ⟨finalElapsed, ?_, ?_⟩
  · rw [computeWidth_clog_decomposition]
    simpa only [computeWidthClogInput, computeWidthLogDone, computeWidthLog, localFrame, start,
      bitLengthState, MachineState.relocate] using hrun
  · simp only [localFrame, bitLengthState, show wordLength 7 = 3 from rfl] at htime hc
    dsimp only [computeWidthLog, start]
    omega

/-- Full literal multiplied state, before adding m and2 or restoring the header. -/
def computeWidthProductDone (s : MachineState) (elapsed : ℕ) : MachineState :=
  (multiplyResult s (s.memory 13) (s.memory 18 + s.memory 5) 0 (s.memory 4) 0).relocate 15 elapsed

theorem computeWidth_multiply_decomposition (tail : Program) :
    computeWidthPrefix ++ tail = computeWidthPrefix.take 15 ++ relocateProgram 15 multiplyPrefix ++
      (computeWidthPrefix.drop 22 ++ tail) := rfl

/-- Actual embedded multiplication, with the source operands supplied by preceding RAM operations. -/
theorem machineSteps_computeWidth_multiply (tail : Program) (oracle : Oracle) (s : MachineState) :
    ∃ elapsed,
      machineSteps (computeWidthPrefix ++ tail) oracle (multiplyFuel (s.memory 18 + s.memory 5))
        (computeWidthMultiplyInput s) = some (computeWidthProductDone s elapsed) ∧
      elapsed ≤ s.elapsed + computeWidthMultiplyPrepareCost s +
        multiplyCost (s.memory 13) (s.memory 18 + s.memory 5) 0 +
        12 * multiplyFuel (s.memory 18 + s.memory 5) := by
  have hlocal := machineSteps_multiply [] oracle s (s.memory 13) (s.memory 18 + s.memory 5) 0 (s.memory 4) 0
  simp only [multiplyProgram, List.append_nil] at hlocal
  obtain ⟨e, he, hc⟩ := machineSteps_relocate (computeWidthPrefix.take 15) multiplyPrefix
    (computeWidthPrefix.drop 22 ++ tail) 15 rfl oracle _ _ _ hlocal
    (s.elapsed + computeWidthMultiplyPrepareCost s)
  refine ⟨e, ?_, ?_⟩
  · rw [computeWidth_multiply_decomposition]
    simpa only [computeWidthMultiplyInput, computeWidthProductDone, multiplyState, MachineState.relocate] using he
  · simp only [multiplyState, multiplyResult_elapsed, Nat.zero_add,
      show wordLength 15 = 4 from rfl] at hc
    omega

theorem computeWidthProductDone_observations (s : MachineState) (elapsed : ℕ) :
    let t := computeWidthProductDone s elapsed
    t.pc = 22 ∧ t.halted = false ∧ t.memory 2 = s.memory 13 * (s.memory 18 + s.memory 5) ∧
    (∀ a, 5 ≤ a → t.memory a = s.memory a) ∧
    t.input = s.input ∧ t.answer = s.answer ∧ t.outputRev = s.outputRev ∧
    t.queryRev = s.queryRev ∧ t.queriesRev = s.queriesRev := by
  have hf := multiplyResult_frame s (s.memory 13) (s.memory 18 + s.memory 5) 0 (s.memory 4) 0
  dsimp only [computeWidthProductDone, MachineState.relocate]
  refine ⟨by rw [hf.1], hf.2.1, ?_, hf.2.2.2.2.2.2.2.2,
    hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩
  simpa only [Nat.zero_add] using
    multiplyResult_accumulator s (s.memory 13) (s.memory 18 + s.memory 5) 0 (s.memory 4) 0

def computeWidthFuel (frame : MachineState) : ℕ :=
  19 + 4 * computeWidthLog frame + multiplyFuel (frame.memory 2 + computeWidthLog frame)

def computeWidthResult (frame : MachineState) (logElapsed productElapsed : ℕ) : MachineState :=
  computeWidthRestored (computeWidthWritten
    (computeWidthProductDone (computeWidthLogDone frame logElapsed) productElapsed))

/-- Full actual execution; the two internal elapsed values arise from the proved relocated loops. -/
theorem machineSteps_computeWidth (tail : Program) (oracle : Oracle) (frame : MachineState) :
    ∃ logElapsed productElapsed,
      machineSteps (computeWidthPrefix ++ tail) oracle (computeWidthFuel frame) (computeWidthEntry frame) =
        some (computeWidthResult frame logElapsed productElapsed) ∧
      logElapsed ≤ frame.elapsed + computeWidthSaveCost frame + 39 + wordLength (frame.memory 14) +
        118 * wordLength (frame.memory 14) ^ 2 + 9 * (4 * computeWidthLog frame + 1) ∧
      productElapsed ≤ logElapsed + 60 + wordLength (frame.memory 13) + wordLength (frame.memory 2) +
        wordLength (computeWidthLog frame) +
        multiplyCost (frame.memory 13) (frame.memory 2 + computeWidthLog frame) 0 +
        12 * multiplyFuel (frame.memory 2 + computeWidthLog frame) := by
  obtain ⟨eLog, hLog, cLog⟩ := machineSteps_computeWidth_clog tail oracle frame
  let sLog := computeWidthLogDone frame eLog
  obtain ⟨eProd, hProd, cProd⟩ := machineSteps_computeWidth_multiply tail oracle sLog
  have hB : sLog.memory 18 + sLog.memory 5 = frame.memory 2 + computeWidthLog frame := by
    simp [sLog, computeWidthLogDone, bitLengthState, computeWidthSaved, MachineState.write]
  rw [hB] at hProd
  have hPrep : machineSteps (computeWidthPrefix ++ tail) oracle 4 sLog = some (computeWidthMultiplyInput sLog) :=
    machineSteps_computeWidth_multiplyPrepare tail oracle sLog
  have hObs := computeWidthProductDone_observations sLog eProd
  have hFinish := machineSteps_computeWidth_finish tail oracle (computeWidthProductDone sLog eProd)
  rw [computeWidth_control_eq _ 22 hObs.1 hObs.2.1] at hFinish
  refine ⟨eLog, eProd, ?_, cLog, ?_⟩
  · have hFuel : computeWidthFuel frame =
        4 + (3 + ((4 * computeWidthLog frame + 1) +
          (4 + (multiplyFuel (frame.memory 2 + computeWidthLog frame) + 7)))) := by
      unfold computeWidthFuel
      omega
    rw [hFuel, machineSteps_add, machineSteps_computeWidth_save, Option.bind_some,
      machineSteps_add, machineSteps_computeWidth_clogPrepare, Option.bind_some,
      machineSteps_add, hLog, Option.bind_some, machineSteps_add, hPrep, Option.bind_some,
      machineSteps_add, hProd, Option.bind_some, hFinish]
    rfl
  · simpa [sLog, computeWidthMultiplyPrepareCost, computeWidthLogDone, bitLengthState,
      computeWidthSaved, MachineState.write, Nat.add_assoc] using cProd

/-- The output is the literal source formula applied to the originally parsed cells. -/
theorem computeWidthResult_budget (frame : MachineState) (logElapsed productElapsed : ℕ) :
    (computeWidthResult frame logElapsed productElapsed).memory 20 =
      frame.memory 0 + 2 + frame.memory 13 * (frame.memory 2 + computeWidthLog frame) := by
  have h := computeWidthProductDone_observations (computeWidthLogDone frame logElapsed) productElapsed
  simp only [computeWidthResult, computeWidthRestored, computeWidthWritten, MachineState.write]
  simp only [show (20 : ℕ) ≠ 3 from by decide, show (20 : ℕ) ≠ 2 from by decide,
    show (20 : ℕ) ≠ 1 from by decide, show (20 : ℕ) ≠ 0 from by decide, ↓reduceIte]
  rw [h.2.2.1, h.2.2.2.1 16 (by decide)]
  simp [computeWidthLogDone, bitLengthState, computeWidthSaved, MachineState.write]
  omega

/-- Header0..3 is restored; all other nonscratch memory, including the entire heap, is unchanged. -/
theorem computeWidthResult_memory (frame : MachineState) (logElapsed productElapsed a : ℕ)
    (ha : a < 4 ∨ (6 < a ∧ (a < 16 ∨ 20 < a))) :
    (computeWidthResult frame logElapsed productElapsed).memory a = frame.memory a := by
  have h := computeWidthProductDone_observations (computeWidthLogDone frame logElapsed) productElapsed
  have hm := h.2.2.2.1
  rcases ha with ha | ⟨hlo, hhi⟩
  · interval_cases a <;>
      simp [computeWidthResult, computeWidthRestored, computeWidthWritten, MachineState.write]
    all_goals first | rw [hm 16 (by decide)] | rw [hm 17 (by decide)] |
      rw [hm 18 (by decide)] | rw [hm 19 (by decide)]
    all_goals simp [computeWidthLogDone, bitLengthState, computeWidthSaved, MachineState.write]
  · have h0 : a ≠ 0 := by omega
    have h1 : a ≠ 1 := by omega
    have h2 : a ≠ 2 := by omega
    have h3 : a ≠ 3 := by omega
    have h4 : a ≠ 4 := by omega
    have h5 : a ≠ 5 := by omega
    have h6 : a ≠ 6 := by omega
    have h16 : a ≠ 16 := by omega
    have h17 : a ≠ 17 := by omega
    have h18 : a ≠ 18 := by omega
    have h19 : a ≠ 19 := by omega
    have h20 : a ≠ 20 := by omega
    simp only [computeWidthResult, computeWidthRestored, computeWidthWritten, MachineState.write,
      h0, h1, h2, h3, h4, h20, ↓reduceIte]
    rw [hm a (by omega)]
    simp [computeWidthLogDone, bitLengthState, computeWidthSaved, MachineState.write,
      h4, h5, h6, h16, h17, h18, h19]

/-- Running exit29 and exact preservation of every input/output/oracle buffer. -/
theorem computeWidthResult_observations (frame : MachineState) (logElapsed productElapsed : ℕ) :
    let t := computeWidthResult frame logElapsed productElapsed
    t.pc = 29 ∧ t.halted = false ∧ t.input = frame.input ∧ t.answer = frame.answer ∧
    t.outputRev = frame.outputRev ∧ t.queryRev = frame.queryRev ∧ t.queriesRev = frame.queriesRev := by
  have h := computeWidthProductDone_observations (computeWidthLogDone frame logElapsed) productElapsed
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2

/-- Exact cost of the final additions and four restores, expressed in the original operands. -/
def computeWidthFinishCost (frame : MachineState) : ℕ :=
  let product := frame.memory 13 * (frame.memory 2 + computeWidthLog frame)
  137 + wordLength product + 2 * wordLength (frame.memory 0) +
    wordLength (product + frame.memory 0) + wordLength (frame.memory 1) +
    wordLength (frame.memory 2) + wordLength (frame.memory 3)

theorem computeWidthResult_elapsed (frame : MachineState) (logElapsed productElapsed : ℕ) :
    (computeWidthResult frame logElapsed productElapsed).elapsed = productElapsed + computeWidthFinishCost frame := by
  have h := computeWidthProductDone_observations (computeWidthLogDone frame logElapsed) productElapsed
  have hm := h.2.2.2.1
  have ht : (computeWidthProductDone (computeWidthLogDone frame logElapsed) productElapsed).elapsed = productElapsed := rfl
  simp [computeWidthResult, computeWidthRestored, computeWidthWritten, computeWidthWriteCost,
    computeWidthRestoreCost, MachineState.write]
  rw [ht, h.2.2.1, hm 16 (by decide), hm 17 (by decide), hm 18 (by decide), hm 19 (by decide)]
  simp [computeWidthLogDone, bitLengthState, computeWidthSaved, MachineState.write, computeWidthFinishCost]
  omega

/-- End-to-end actual computation with genuine operand/address caps and quadratic word cost.
The cap facts concern only the given RAM values and arithmetic expressions, not any execution estimate. -/
theorem machineSteps_computeWidth_spec (tail : Program) (oracle : Oracle) (frame : MachineState) (N : ℕ)
    (hk : frame.memory 1 ≤ N) (hf : frame.memory 3 ≤ N)
    (hL : frame.memory 13 ≤ N) (hw : frame.memory 14 ≤ N)
    (hsum : frame.memory 2 + computeWidthLog frame ≤ N)
    (hbudget : frame.memory 0 + 2 + frame.memory 13 * (frame.memory 2 + computeWidthLog frame) ≤ N) :
    ∃ result,
      machineSteps (computeWidthPrefix ++ tail) oracle (computeWidthFuel frame) (computeWidthEntry frame) = some result ∧
      result.pc = 29 ∧ result.halted = false ∧
      result.memory 20 = frame.memory 0 + 2 + frame.memory 13 * (frame.memory 2 + computeWidthLog frame) ∧
      (∀ a, a < 4 ∨ (6 < a ∧ (a < 16 ∨ 20 < a)) → result.memory a = frame.memory a) ∧
      result.input = frame.input ∧ result.answer = frame.answer ∧ result.outputRev = frame.outputRev ∧
      result.queryRev = frame.queryRev ∧ result.queriesRev = frame.queriesRev ∧
      result.elapsed ≤ frame.elapsed + 3000 * wordLength N ^ 2 := by
  obtain ⟨eLog, eProd, hrun, cLog, cProd⟩ := machineSteps_computeWidth tail oracle frame
  have hObs := computeWidthResult_observations frame eLog eProd
  refine ⟨_, hrun, hObs.1, hObs.2.1, computeWidthResult_budget frame eLog eProd,
    computeWidthResult_memory frame eLog eProd, hObs.2.2.1, hObs.2.2.2.1,
    hObs.2.2.2.2.1, hObs.2.2.2.2.2.1, hObs.2.2.2.2.2.2, ?_⟩
  rw [computeWidthResult_elapsed]
  have hm : frame.memory 0 ≤ N := by omega
  have hp : frame.memory 2 ≤ N := by omega
  have hlog : computeWidthLog frame ≤ N := by omega
  have hwm := wordLength_mono hm
  have hwk := wordLength_mono hk
  have hwp := wordLength_mono hp
  have hwf := wordLength_mono hf
  have hwL := wordLength_mono hL
  have hww := wordLength_mono hw
  have hwlog := wordLength_mono hlog
  have hwsum := wordLength_mono hsum
  have hW : 1 ≤ wordLength N := Nat.succ_le_iff.mpr (wordLength_pos N)
  have hWW : wordLength N ≤ wordLength N ^ 2 := by nlinarith only [hW]
  have hwsq := Nat.pow_le_pow_left hww 2
  have hlogBits : computeWidthLog frame ≤ wordLength N := by
    rw [computeWidthLog, clog_succ_eq_bits_length]
    exact bits_length_le_wordLength_of_le hw
  have hsumBits := bits_length_le_wordLength_of_le hsum
  have hSave : computeWidthSaveCost frame ≤ 48 + 4 * wordLength N := by
    unfold computeWidthSaveCost
    omega
  have hFuel : multiplyFuel (frame.memory 2 + computeWidthLog frame) ≤ 7 * wordLength N + 1 := by
    have := multiplyFuel_le (frame.memory 2 + computeWidthLog frame)
    omega
  have hMul : multiplyCost (frame.memory 13) (frame.memory 2 + computeWidthLog frame) 0 ≤
      1600 * wordLength N ^ 2 := by
    have hc := multiplyCost_le (frame.memory 13) (frame.memory 2 + computeWidthLog frame) 0
    simp only [show wordLength 0 = 1 from rfl] at hc
    have ha : (frame.memory 2 + computeWidthLog frame).bits.length + 1 ≤ 2 * wordLength N := by omega
    have hb : wordLength (frame.memory 13) + wordLength (frame.memory 2 + computeWidthLog frame) + 1 + 1 ≤
        4 * wordLength N := by omega
    have hprod := Nat.mul_le_mul_left 200 (Nat.mul_le_mul ha hb)
    nlinarith only [hc, hprod]
  have hproduct : frame.memory 13 * (frame.memory 2 + computeWidthLog frame) ≤ N := by omega
  have hproductm : frame.memory 13 * (frame.memory 2 + computeWidthLog frame) + frame.memory 0 ≤ N := by omega
  have hwproduct := wordLength_mono hproduct
  have hwproductm := wordLength_mono hproductm
  have hFinish : computeWidthFinishCost frame ≤ 137 + 7 * wordLength N := by
    dsimp only [computeWidthFinishCost]
    omega
  nlinarith only [cLog, cProd, hSave, hFuel, hMul, hFinish, hwm, hwk, hwp, hwf,
    hwL, hww, hwlog, hwsq, hlogBits, hW, hWW]

/-- Identification with the immutable source B, using the actual parsed metadata cells. -/
theorem computeWidthResult_network_budget (Φ : Network) (m : ℕ) (frame : MachineState)
    (hm : frame.memory 0 = m) (hp : frame.memory 2 = Φ.p)
    (hL : frame.memory 13 = Φ.depth) (hw : frame.memory 14 = Φ.maxWidth)
    (logElapsed productElapsed : ℕ) :
    (computeWidthResult frame logElapsed productElapsed).memory 20 = Φ.B m := by
  rw [computeWidthResult_budget]
  simp only [computeWidthLog, hm, hp, hL, hw, Network.B]

end Autoformalization.ReLUQuadrature
