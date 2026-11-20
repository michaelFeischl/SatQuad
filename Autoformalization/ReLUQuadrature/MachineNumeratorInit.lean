module

public import Autoformalization.ReLUQuadrature.MachineNumeratorInitSteps

import Mathlib.Tactic.Linarith

/-! Actual answer decoding and zero padding for the source numerator array. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

private theorem numeratorAnswerEntry_eq (s : MachineState) (base : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hp : s.memory 5 = base) : answerBitsEntry s base = s := by
  cases s
  simp_all [answerBitsEntry, MachineState.write]
  funext a
  by_cases h5 : a = 5 <;> simp_all

theorem machineSteps_numeratorInit_read (tail : Program) (oracle : Oracle) (s : MachineState)
    (count N : ℕ) (rest : List Bool) (hpc : s.pc = 5) (hh : s.halted = false)
    (hp : s.memory 5 = 33) (hcap : 33 + count.bits.length ≤ N)
    (ha : s.answer = encodeNat count ++ rest) :
    ∃ result,
      machineSteps (numeratorInitPrefix ++ tail) oracle (10 * count.bits.length + 6) s = some result ∧
      result.pc = 18 ∧ result.halted = false ∧ result.memory 4 = count.bits.length ∧
      result.memory 5 = 33 + count.bits.length ∧ result.answer = rest ∧
      result.input = s.input ∧ result.outputRev = s.outputRev ∧ result.queryRev = s.queryRev ∧
      result.queriesRev = s.queriesRev ∧
      (∀ a, a < 4 ∨ 8 < a → result.memory a = storeWordsMemory s.memory 33 (count.bits.map Bool.toNat) a) ∧
      result.elapsed ≤ s.elapsed + 300 * (count.bits.length + 1) * wordLength N +
        (10 * count.bits.length + 6) * 9 := by
  let localStart := {s with pc := 0}
  obtain ⟨r, hr, rpc, rh, r4, r5, _, _, ra, ri, ro, rq, rhist, _, rm, rc⟩ :=
    machineSteps_readAnswerBits_spec [] oracle localStart count 33 N (by decide) hcap rest ha
  have he := numeratorAnswerEntry_eq localStart 33 rfl hh hp
  simp only [List.append_nil, he] at hr
  let suffix := numeratorPaddingInstructions ++ relocateProgram 22 fillPrefix ++ tail
  obtain ⟨elapsed, hrun, hcost⟩ := machineSteps_relocate numeratorInitInstructions readAnswerBitsPrefix suffix
    5 rfl oracle (10 * count.bits.length + 6) localStart r hr s.elapsed
  rw [numeratorInit_relocate_entry s 5 hpc] at hrun
  refine ⟨r.relocate 5 elapsed, ?_, ?_, rh, r4, r5, ra, ri, ro, rq, rhist, rm, ?_⟩
  · simpa only [numeratorInitPrefix, suffix, List.append_assoc] using hrun
  · change 5 + r.pc = 18
    omega
  · change elapsed + s.elapsed ≤ s.elapsed + r.elapsed +
      (10 * count.bits.length + 6) * (3 * wordLength 5) at hcost
    change r.elapsed ≤ s.elapsed + 300 * (count.bits.length + 1) * wordLength N at rc
    have hw : wordLength 5 = 3 := rfl
    rw [hw] at hcost
    change elapsed ≤ _
    omega

theorem machineSteps_numeratorInit_padding (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 18) (hh : s.halted = false) :
    ∃ elapsed,
      machineSteps (numeratorInitPrefix ++ tail) oracle 4 s =
        some ((numeratorPaddingResult {s with pc := 0}).relocate 18 elapsed) ∧
      elapsed ≤ s.elapsed + 106 + wordLength (s.memory 4) + wordLength (s.memory 0) := by
  let pre := numeratorInitInstructions ++ relocateProgram 5 readAnswerBitsPrefix
  let suffix := relocateProgram 22 fillPrefix ++ tail
  have hr := machineSteps_numeratorPadding [] oracle {s with pc := 0} rfl hh
  simp only [List.append_nil] at hr
  obtain ⟨elapsed, hrun, hc⟩ := machineSteps_relocate pre numeratorPaddingInstructions suffix 18
    (by decide) oracle 4 {s with pc := 0} _ hr s.elapsed
  rw [numeratorInit_relocate_entry s 18 hpc] at hrun
  refine ⟨elapsed, ?_, ?_⟩
  · have he : relocateProgram 18 numeratorPaddingInstructions = numeratorPaddingInstructions := rfl
    simpa only [pre, suffix, he, numeratorInitPrefix, List.append_assoc] using hrun
  · change elapsed + s.elapsed ≤ s.elapsed +
      (s.elapsed + 46 + wordLength (s.memory 4) + wordLength (s.memory 0)) + 4 * (3 * wordLength 18) at hc
    have hw : wordLength 18 = 5 := rfl
    rw [hw] at hc
    omega

theorem machineSteps_numeratorInit_fill (tail : Program) (oracle : Oracle) (s : MachineState)
    (count base N : ℕ) (hpc : s.pc = 22) (hh : s.halted = false)
    (h4 : s.memory 4 = count) (h5 : s.memory 5 = base) (h6 : s.memory 6 = 0)
    (hp : 32 ≤ base) (hcap : base + count ≤ N) :
    ∃ result,
      machineSteps (numeratorInitPrefix ++ tail) oracle (5 * count + 2) s = some result ∧
      result.pc = 28 ∧ result.halted = false ∧ result.memory 5 = base + count ∧
      result.input = s.input ∧ result.answer = s.answer ∧ result.outputRev = s.outputRev ∧
      result.queryRev = s.queryRev ∧ result.queriesRev = s.queriesRev ∧
      (∀ a, a < 4 ∨ 7 < a → result.memory a = storeWordsMemory s.memory base (List.replicate count 0) a) ∧
      result.elapsed ≤ s.elapsed + 100 * (count + 1) * wordLength N + (5 * count + 2) * 15 := by
  let localStart := {s with pc := 0}
  obtain ⟨r, hr, rpc, rh, _, r5, _, _, ri, ra, ro, rq, rhist, _, rm, _, rc⟩ :=
    machineSteps_fill_spec [] oracle localStart count base 0 N hp hcap (Nat.zero_le _)
  have he := fillEntry_eq_self localStart rfl hh
  rw [h4, h5, h6] at he
  simp only [List.append_nil, he] at hr
  let pre := numeratorInitInstructions ++ relocateProgram 5 readAnswerBitsPrefix ++ numeratorPaddingInstructions
  obtain ⟨elapsed, hrun, hc⟩ := machineSteps_relocate pre fillPrefix tail 22
    (by decide) oracle (5 * count + 2) localStart r hr s.elapsed
  rw [numeratorInit_relocate_entry s 22 hpc] at hrun
  refine ⟨r.relocate 22 elapsed, ?_, ?_, rh, r5, ri, ra, ro, rq, rhist, rm, ?_⟩
  · simpa only [pre, numeratorInitPrefix, List.append_assoc] using hrun
  · change 22 + r.pc = 28
    omega
  · change elapsed + s.elapsed ≤ s.elapsed + r.elapsed + (5 * count + 2) * (3 * wordLength 22) at hc
    change r.elapsed ≤ s.elapsed + 100 * (count + 1) * wordLength N at rc
    have hw : wordLength 22 = 5 := rfl
    rw [hw] at hc
    change elapsed ≤ _
    omega

private theorem numeratorInit_store_composition (memory : ℕ → ℕ) (count m : ℕ) :
    storeWordsMemory (storeWordsMemory (storeWordsMemory memory 32 [0]) 33 (count.bits.map Bool.toNat))
      (33 + count.bits.length) (List.replicate (m + 1) 0) =
    storeWordsMemory memory 32 ((numeratorInitialBits count m).map Bool.toNat) := by
  have h : (numeratorInitialBits count m).map Bool.toNat =
      [0] ++ (count.bits.map Bool.toNat ++ List.replicate (m + 1) 0) := by
    simp [numeratorInitialBits]
  rw [h, storeWordsMemory_append, storeWordsMemory_append]
  simp

private theorem numeratorInit_cost_absorb (start read padding finish b m W : ℕ)
    (hw : 0 < W)
    (hr : read ≤ start + 94 + 300 * (b + 1) * W + (10 * b + 6) * 9)
    (hp : padding ≤ read + 108 * W)
    (hf : finish ≤ padding + 100 * (m + 2) * W + (5 * (m + 1) + 2) * 15) :
    finish ≤ start + 2000 * (b + m + 1) * W := by
  have hbW := Nat.le_mul_of_pos_right b hw
  have hmW := Nat.le_mul_of_pos_right m hw
  nlinarith only [hw, hr, hp, hf, hbW, hmW]

/-- The numerator's initial low-first array is produced from the actual canonical answer stream.
Only its bit length enters addressing caps; the represented count is never loaded as a word. -/
theorem machineSteps_numeratorInit (tail : Program) (oracle : Oracle) (s : MachineState)
    (count m N : ℕ) (rest : List Bool) (hpc : s.pc = 0) (hh : s.halted = false)
    (hm : s.memory 0 = m) (ha : s.answer = encodeNat count ++ rest)
    (hcap : 32 + (count.bits.length + m + 2) ≤ N) :
    ∃ result,
      machineSteps (numeratorInitPrefix ++ tail) oracle (10 * count.bits.length + 5 * m + 22) s = some result ∧
      result.pc = 28 ∧ result.halted = false ∧ result.memory 16 = 32 ∧ result.memory 17 = 33 ∧
      result.memory 18 = count.bits.length ∧ result.memory 5 = 32 + (count.bits.length + m + 2) ∧
      result.answer = rest ∧ result.input = s.input ∧ result.outputRev = s.outputRev ∧
      result.queryRev = s.queryRev ∧ result.queriesRev = s.queriesRev ∧
      (∀ a, (a < 4 ∨ 9 < a) → a ≠ 16 → a ≠ 17 → a ≠ 18 →
        result.memory a = storeWordsMemory s.memory 32 ((numeratorInitialBits count m).map Bool.toNat) a) ∧
      result.elapsed ≤ s.elapsed + 2000 * (count.bits.length + m + 1) * wordLength N := by
  let setup := numeratorInitSetupResult s
  have hsetup : machineSteps (numeratorInitPrefix ++ tail) oracle 5 s = some setup := by
    simpa only [numeratorInitPrefix, List.append_assoc] using
      machineSteps_numeratorInit_setup (relocateProgram 5 readAnswerBitsPrefix ++
        numeratorPaddingInstructions ++ relocateProgram 22 fillPrefix ++ tail) oracle s hpc hh
  have hs5 : setup.memory 5 = 33 := by simp [setup, numeratorInitSetupResult, MachineState.write]
  obtain ⟨read, hreadRun, hreadPC, hreadH, hread4, hread5, hreadA, hreadI, hreadO,
      hreadQ, hreadHist, hreadMem, hreadCost⟩ :=
    machineSteps_numeratorInit_read tail oracle setup count N rest rfl rfl hs5 (by omega) ha
  have readLow (a : ℕ) (hc : a < 4 ∨ 8 < a) (hb : a < 33) : read.memory a = setup.memory a := by
    rw [hreadMem a hc, storeWordsMemory_outside _ _ _ _ (Or.inl hb)]
  have r0 : read.memory 0 = m := by
    rw [readLow 0 (by decide) (by decide)]
    simpa [setup, numeratorInitSetupResult, MachineState.write] using hm
  have r16 : read.memory 16 = 32 := by
    rw [readLow 16 (by decide) (by decide)]
    simp [setup, numeratorInitSetupResult, MachineState.write]
  have r17 : read.memory 17 = 33 := by
    rw [readLow 17 (by decide) (by decide)]
    simp [setup, numeratorInitSetupResult, MachineState.write]
  obtain ⟨paddingElapsed, hpaddingRun, hpaddingCost⟩ :=
    machineSteps_numeratorInit_padding tail oracle read hreadPC hreadH
  let padding := (numeratorPaddingResult {read with pc := 0}).relocate 18 paddingElapsed
  have p4 : padding.memory 4 = m + 1 := by
    simp [padding, MachineState.relocate, numeratorPaddingResult, MachineState.write, r0]
  have p5 : padding.memory 5 = 33 + count.bits.length := by
    simp [padding, MachineState.relocate, numeratorPaddingResult, MachineState.write, hread5]
  have p6 : padding.memory 6 = 0 := by
    simp [padding, MachineState.relocate, numeratorPaddingResult, MachineState.write]
  obtain ⟨result, hfillRun, hfillPC, hfillH, hfill5, hfillI, hfillA, hfillO, hfillQ,
      hfillHist, hfillMem, hfillCost⟩ :=
    machineSteps_numeratorInit_fill tail oracle padding (m + 1) (33 + count.bits.length) N
      rfl rfl p4 p5 p6 (by omega) (by omega)
  have fillLow (a : ℕ) (hc : a < 4 ∨ 7 < a) (hb : a < 33 + count.bits.length) :
      result.memory a = padding.memory a := by
    rw [hfillMem a hc, storeWordsMemory_outside _ _ _ _ (Or.inl hb)]
  refine ⟨result, ?_, hfillPC, hfillH, ?_, ?_, ?_, by omega, hfillA.trans hreadA,
    hfillI.trans hreadI, hfillO.trans hreadO, hfillQ.trans hreadQ, hfillHist.trans hreadHist, ?_, ?_⟩
  · rw [show 10 * count.bits.length + 5 * m + 22 =
        5 + ((10 * count.bits.length + 6) + (4 + (5 * (m + 1) + 2))) by omega,
      machineSteps_add, hsetup, Option.bind_some, machineSteps_add, hreadRun,
      Option.bind_some, machineSteps_add, hpaddingRun, Option.bind_some]
    exact hfillRun
  · rw [fillLow 16 (by decide) (by omega)]
    simp [padding, MachineState.relocate, numeratorPaddingResult, MachineState.write, r16]
  · rw [fillLow 17 (by decide) (by omega)]
    simp [padding, MachineState.relocate, numeratorPaddingResult, MachineState.write, r17]
  · rw [fillLow 18 (by decide) (by omega)]
    simp [padding, MachineState.relocate, numeratorPaddingResult, MachineState.write, hread4]
  · intro a hc h16 h17 h18
    rw [hfillMem a (by omega)]
    have pMem : padding.memory a = read.memory a :=
      numeratorPaddingResult_memory {read with pc := 0} a (by omega) (by omega) (by omega) h18
    rw [storeWordsMemory_congr_at _ read.memory _ _ a pMem]
    rw [storeWordsMemory_congr_at _ (storeWordsMemory setup.memory 33 (count.bits.map Bool.toNat)) _ _ a
      (hreadMem a (by omega))]
    have sMem : setup.memory a = storeWordsMemory s.memory 32 [0] a :=
      numeratorInitSetupResult_memory s a (by omega) (by omega) h16 h17
    have sStore := storeWordsMemory_congr_at setup.memory (storeWordsMemory s.memory 32 [0])
      33 (count.bits.map Bool.toNat) a sMem
    rw [storeWordsMemory_congr_at _ _ _ _ a sStore, numeratorInit_store_composition]
  · have hb := wordLength_mono (show count.bits.length ≤ N by omega)
    have hmW := wordLength_mono (show m ≤ N by omega)
    have hw := wordLength_pos N
    have hpadBound : padding.elapsed ≤ read.elapsed + 108 * wordLength N := by
      change paddingElapsed ≤ _
      rw [hread4, r0] at hpaddingCost
      omega
    have hreadBound : read.elapsed ≤ s.elapsed + 94 + 300 * (count.bits.length + 1) * wordLength N +
        (10 * count.bits.length + 6) * 9 := hreadCost
    exact numeratorInit_cost_absorb s.elapsed read.elapsed padding.elapsed result.elapsed
      count.bits.length m (wordLength N) hw hreadBound hpadBound hfillCost

end Autoformalization.ReLUQuadrature
