module

public import Autoformalization.ReLUQuadrature.MachineNumeratorOutputSteps

import Mathlib.Tactic.Linarith

/-! Full actual numerator stream: initialization, carry, canonical-length scan, and bit emission. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

private theorem numeratorOutput_embed (tail : Program) (oracle : Oracle)
    (pre block post : Program) (offset steps : ℕ) (hlen : pre.length = offset)
    (hprogram : numeratorOutputPrefix ++ tail = pre ++ relocateProgram offset block ++ post)
    (s t : MachineState) (hpc : s.pc = offset)
    (hrun : machineSteps block oracle steps {s with pc := 0} = some t) :
    ∃ elapsed,
      machineSteps (numeratorOutputPrefix ++ tail) oracle steps s = some (t.relocate offset elapsed) ∧
      elapsed ≤ t.elapsed + steps * (3 * wordLength offset) := by
  obtain ⟨elapsed, he, hc⟩ := machineSteps_relocate pre block post offset hlen oracle steps
    {s with pc := 0} t hrun s.elapsed
  rw [numeratorInit_relocate_entry s offset hpc, ← hprogram] at he
  exact ⟨elapsed, he, by change elapsed + s.elapsed ≤ s.elapsed + t.elapsed + steps * (3 * wordLength offset) at hc; omega⟩

/-- Canonical-prefix cell facts are derived from the actual arbitrary padded Boolean array. -/
theorem numeratorOutput_canonical_cells (memory : ℕ → ℕ) (base : ℕ) (bits : List Bool)
    (hmem : ∀ i : Fin bits.length, memory (base+i.val) = bits[i.val].toNat) :
    ∀ i : Fin (lowBitsValue bits).bits.length,
      memory (base+i.val) = (lowBitsValue bits).bits[i.val].toNat := by
  intro i
  have hi := i.isLt.trans_le (lowBitsValue_bits_length_le bits)
  have hg := congrArg (fun xs : List Bool => xs[i.val]?) (lowBitsValue_bits_take bits)
  rw [List.getElem?_take_of_lt i.isLt, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem i.isLt] at hg
  exact (hmem ⟨i.val, hi⟩).trans (congrArg Bool.toNat (Option.some.inj hg))

private theorem numeratorOutput_cost_absorb (start init prep carry scanPrep scan emitPrep finish
    b m carrySteps scanSteps sig W : ℕ) (hw : 0 < W)
    (hi : init ≤ start + 2000 * (b+m+1) * W)
    (hp : prep ≤ init + 154 * W)
    (hc : carry ≤ prep + 200 * (b+m+3) * W + carrySteps * 18)
    (hsp : scanPrep ≤ carry + 63 * W)
    (hs : scan ≤ scanPrep + 300 * (b+m+3) * W + scanSteps * 18)
    (hep : emitPrep ≤ scan + 61 * W)
    (he : finish ≤ emitPrep + 300 * (sig+1) * W + (10*sig+7) * 18)
    (hcs : carrySteps ≤ 5*(b+m+2)+5) (hss : scanSteps ≤ 8*(b+m+2)+4)
    (hl : sig ≤ b+m+2) : finish ≤ start + 20000 * (b+m+1) * W := by
  have hbW := Nat.le_mul_of_pos_right b hw
  have hmW := Nat.le_mul_of_pos_right m hw
  have hsig := Nat.mul_le_mul_right W hl
  nlinarith only [hw, hi, hp, hc, hsp, hs, hep, he, hcs, hss, hl, hbW, hmW, hsig]

/-- The numerator is read, updated, canonicalized and written by the actual closed instruction prefix. -/
theorem machineSteps_numeratorOutput (tail : Program) (oracle : Oracle) (s : MachineState)
    (count m N : ℕ) (rest : List Bool) (hpc : s.pc = 0) (hh : s.halted = false)
    (hm : s.memory 0 = m) (ha : s.answer = encodeNat count ++ rest)
    (hcap : 32 + (count.bits.length + m + 2) ≤ N) :
    ∃ steps result,
      steps ≤ 100 * (count.bits.length + m + 1) ∧
      machineSteps (numeratorOutputPrefix ++ tail) oracle steps s = some result ∧
      result.pc = 71 ∧ result.halted = false ∧
      result.outputBits = s.outputBits ++ encodeNat (2 * count + 2 ^ m) ∧
      result.answer = rest ∧ result.input = s.input ∧ result.queryRev = s.queryRev ∧
      result.queriesRev = s.queriesRev ∧
      (∀ a, (a < 4 ∨ 9 < a) → a ≠ 16 → a ≠ 17 → a ≠ 18 → a ≠ 19 →
        result.memory a = storeWordsMemory s.memory 32 ((numeratorUpdatedBits count m).map Bool.toNat) a) ∧
      result.elapsed ≤ s.elapsed + 20000 * (count.bits.length + m + 1) * wordLength N := by
  let bits := numeratorUpdatedBits count m
  have hlen : bits.length = count.bits.length + m + 2 := by
    rw [numeratorUpdatedBits_length, numeratorInitialBits_length]
  have hsig : (lowBitsValue bits).bits.length ≤ bits.length := lowBitsValue_bits_length_le bits
  let afterInit := numeratorCarrySetupInstructions ++ relocateProgram 33 incrementBitsPrefix ++
    numeratorScanSetupInstructions ++ relocateProgram 43 significantBitsPrefix ++
    numeratorEmitSetupInstructions ++ relocateProgram 56 emitBitsPrefix ++ tail
  obtain ⟨init, hir, hipc, hih, hi16, hi17, hi18, hi5, hia, hii, hio, hiq, hihist, himem, hicost⟩ :=
    machineSteps_numeratorInit afterInit oracle s count m N rest hpc hh hm ha hcap
  have hiRun : machineSteps (numeratorOutputPrefix ++ tail) oracle
      (10 * count.bits.length + 5 * m + 22) s = some init := by
    simpa only [afterInit, numeratorOutputPrefix, List.append_assoc] using hir
  have hi0 : init.memory 0 = m := by
    rw [himem 0 (by decide) (by decide) (by decide) (by decide),
      storeWordsMemory_outside _ _ _ _ (Or.inl (by decide))]
    exact hm
  let afterPrep := relocateProgram 33 incrementBitsPrefix ++ numeratorScanSetupInstructions ++
    relocateProgram 43 significantBitsPrefix ++ numeratorEmitSetupInstructions ++ relocateProgram 56 emitBitsPrefix ++ tail
  have hlocalPrep := machineSteps_numeratorCarrySetup [] oracle {init with pc := 0} rfl hih
  simp only [List.append_nil] at hlocalPrep
  obtain ⟨prepElapsed, hpRun, hpCost⟩ := numeratorOutput_embed tail oracle numeratorInitPrefix
    numeratorCarrySetupInstructions afterPrep 28 5 (by decide) (by rfl) init _ hipc hlocalPrep
  let prep := (numeratorCarrySetupResult {init with pc := 0}).relocate 28 prepElapsed
  have prepMem (a : ℕ) (hc : a < 4 ∨ 9 < a) (h19 : a ≠ 19) : prep.memory a = init.memory a :=
    numeratorCarrySetupResult_memory {init with pc := 0} a hc h19
  have p5 : prep.memory 5 = 32 + m := by
    simp [prep, MachineState.relocate, numeratorCarrySetupResult, MachineState.write, hi16, hi0]
  have p16 : prep.memory 16 = 32 := (prepMem 16 (by decide) (by decide)).trans hi16
  have p19 : prep.memory 19 = bits.length := by
    simp [prep, MachineState.relocate, numeratorCarrySetupResult, MachineState.write, hi18, hi0, hlen]
  have pCells (i : Fin (numeratorInitialBits count m).length) :
      prep.memory (32+i.val) = (numeratorInitialBits count m)[i.val].toNat := by
    rw [prepMem _ (by omega) (by omega), himem _ (by omega) (by omega) (by omega) (by omega)]
    have h := storeWordsMemory_get s.memory 32 ((numeratorInitialBits count m).map Bool.toNat)
      ⟨i.val, by simp⟩
    simpa using h
  obtain ⟨carrySteps, cr, hcs, hcr, hcpc, hch, hci, hca, hco, hcq, hchist, hcmem, hccost⟩ :=
    machineSteps_numeratorCarry [] oracle {prep with pc := 0} count m 32 N (by decide)
      (by simpa only [numeratorInitialBits_length] using hcap) pCells
  have hcEntry := incrementBitsEntry_eq_self {prep with pc := 0} rfl (show prep.halted = false from rfl)
  rw [p5] at hcEntry
  simp only [List.append_nil, hcEntry] at hcr
  let carryPre := numeratorInitPrefix ++ numeratorCarrySetupInstructions
  let carryPost := numeratorScanSetupInstructions ++ relocateProgram 43 significantBitsPrefix ++
    numeratorEmitSetupInstructions ++ relocateProgram 56 emitBitsPrefix ++ tail
  obtain ⟨carryElapsed, hcRun, hcCost⟩ := numeratorOutput_embed tail oracle carryPre incrementBitsPrefix
    carryPost 33 carrySteps (by decide) (by rfl) prep cr rfl hcr
  let carry := cr.relocate 33 carryElapsed
  have carryMem (a : ℕ) (hc : a < 5 ∨ 8 < a) :
      carry.memory a = storeWordsMemory prep.memory 32 (bits.map Bool.toNat) a := hcmem a hc
  have carryLow (a : ℕ) (hc : a < 5 ∨ 8 < a) (hb : a < 32) : carry.memory a = prep.memory a := by
    rw [carryMem a hc, storeWordsMemory_outside _ _ _ _ (Or.inl hb)]
  have c16 : carry.memory 16 = 32 := (carryLow 16 (by decide) (by decide)).trans p16
  have c19 : carry.memory 19 = bits.length := (carryLow 19 (by decide) (by decide)).trans p19
  have carryOriginal (a : ℕ) (hc : a < 4 ∨ 9 < a) (h16 : a ≠ 16) (h17 : a ≠ 17)
      (h18 : a ≠ 18) (h19 : a ≠ 19) :
      carry.memory a = storeWordsMemory s.memory 32 (bits.map Bool.toNat) a := by
    rw [carryMem a (by omega)]
    have he := (prepMem a hc h19).trans (himem a hc h16 h17 h18)
    rw [storeWordsMemory_congr_at _ _ _ _ a he]
    have hreplace := storeWordsMemory_replace_middle s.memory 32 []
      ((numeratorInitialBits count m).map Bool.toNat) (bits.map Bool.toNat) []
      (by simp only [List.length_map]; exact (numeratorUpdatedBits_length count m).symm)
    simpa only [List.nil_append, List.append_nil, List.length_nil, Nat.add_zero] using congrFun hreplace a
  have cCells (i : Fin bits.length) : carry.memory (32+i.val) = bits[i.val].toNat := by
    rw [carryMem _ (by omega)]
    have h := storeWordsMemory_get prep.memory 32 (bits.map Bool.toNat) ⟨i.val,by simp⟩
    simpa using h
  have hcPC : carry.pc = 41 := by change 33 + cr.pc = 41; omega
  let scanSetupPre := carryPre ++ relocateProgram 33 incrementBitsPrefix
  let scanSetupPost := relocateProgram 43 significantBitsPrefix ++ numeratorEmitSetupInstructions ++
    relocateProgram 56 emitBitsPrefix ++ tail
  have hsplocal := machineSteps_numeratorScanSetup [] oracle {carry with pc := 0} rfl hch
  simp only [List.append_nil] at hsplocal
  obtain ⟨scanPrepElapsed, hspRun, hspCost⟩ := numeratorOutput_embed tail oracle scanSetupPre
    numeratorScanSetupInstructions scanSetupPost 41 2 (by decide) (by rfl) carry _ hcPC hsplocal
  let scanPrep := (numeratorScanSetupResult {carry with pc := 0}).relocate 41 scanPrepElapsed
  have scanPrepMem (a : ℕ) (hc : a < 4 ∨ 9 < a) : scanPrep.memory a = carry.memory a :=
    numeratorScanSetupResult_memory {carry with pc := 0} a hc
  have sp4 : scanPrep.memory 4 = bits.length := by
    simp [scanPrep, MachineState.relocate, numeratorScanSetupResult, MachineState.write, c19]
  have sp5 : scanPrep.memory 5 = 32 := by
    simp [scanPrep, MachineState.relocate, numeratorScanSetupResult, MachineState.write, c16]
  have spCells (i : Fin bits.length) : scanPrep.memory (32+i.val) = bits[i.val].toNat :=
    (scanPrepMem _ (by omega)).trans (cCells i)
  obtain ⟨scanSteps, sr, hss, hsr, hspc, hsh, hs4, hs5, hs6, hs7, hs8, hsi, hsa, hso,
      hsq, hshist, hsmem, hscost⟩ :=
    machineSteps_significantBits_spec [] oracle {scanPrep with pc := 0} bits 32 N (by decide)
      (by rwa [hlen]) spCells
  have hsEntry := significantBitsEntry_eq_self {scanPrep with pc := 0} rfl (show scanPrep.halted = false from rfl)
  rw [sp4, sp5] at hsEntry
  simp only [List.append_nil, hsEntry] at hsr
  let scanPre := scanSetupPre ++ numeratorScanSetupInstructions
  let scanPost := numeratorEmitSetupInstructions ++ relocateProgram 56 emitBitsPrefix ++ tail
  obtain ⟨scanElapsed, hsRun, hsCost⟩ := numeratorOutput_embed tail oracle scanPre significantBitsPrefix
    scanPost 43 scanSteps (by decide) (by rfl) scanPrep sr rfl hsr
  let scan := sr.relocate 43 scanElapsed
  have scanMem (a : ℕ) (hc : a < 4 ∨ 9 < a) : scan.memory a = carry.memory a :=
    (hsmem a hc).trans (scanPrepMem a hc)
  have s16 : scan.memory 16 = 32 := (scanMem 16 (by decide)).trans c16
  have hsPC : scan.pc = 54 := by change 43 + sr.pc = 54; omega
  let emitSetupPre := scanPre ++ relocateProgram 43 significantBitsPrefix
  let emitSetupPost := relocateProgram 56 emitBitsPrefix ++ tail
  have heplocal := machineSteps_numeratorEmitSetup [] oracle {scan with pc := 0} rfl hsh
  simp only [List.append_nil] at heplocal
  obtain ⟨emitPrepElapsed, hepRun, hepCost⟩ := numeratorOutput_embed tail oracle emitSetupPre
    numeratorEmitSetupInstructions emitSetupPost 54 2 (by decide) (by rfl) scan _ hsPC heplocal
  let emitPrep := (numeratorEmitSetupResult {scan with pc := 0}).relocate 54 emitPrepElapsed
  have emitPrepMem (a : ℕ) (hc : a < 4 ∨ 9 < a) : emitPrep.memory a = carry.memory a :=
    (numeratorEmitSetupResult_memory {scan with pc := 0} a hc).trans (scanMem a hc)
  have ep4 : emitPrep.memory 4 = (lowBitsValue bits).bits.length := by
    simp [emitPrep, MachineState.relocate, numeratorEmitSetupResult, MachineState.write, scan, hs7]
  have ep5 : emitPrep.memory 5 = 32 := by
    simp [emitPrep, MachineState.relocate, numeratorEmitSetupResult, MachineState.write, s16]
  have epCells (i : Fin bits.length) : emitPrep.memory (32+i.val) = bits[i.val].toNat :=
    (emitPrepMem _ (by omega)).trans (cCells i)
  have hcanonical := numeratorOutput_canonical_cells emitPrep.memory 32 bits epCells
  obtain ⟨er, her, hepc, heh, he4, he5, he7, he8, he9, heout, hei, hea, heq, hehist, hemem, hecost⟩ :=
    machineSteps_emitBits_spec [] oracle {emitPrep with pc := 0} (lowBitsValue bits).bits 32 N
      (by decide) (by omega) hcanonical
  have heEntry := emitBitsEntry_eq_self {emitPrep with pc := 0} rfl (show emitPrep.halted = false from rfl)
  rw [ep4, ep5] at heEntry
  simp only [List.append_nil, heEntry] at her
  let emitPre := emitSetupPre ++ numeratorEmitSetupInstructions
  obtain ⟨finalElapsed, heRun, heCost⟩ := numeratorOutput_embed tail oracle emitPre emitBitsPrefix
    tail 56 (10 * (lowBitsValue bits).bits.length + 7) (by decide) (by rfl) emitPrep er rfl her
  let result := er.relocate 56 finalElapsed
  let totalSteps := (10 * count.bits.length + 5 * m + 22) +
    (5 + (carrySteps + (2 + (scanSteps + (2 + (10 * (lowBitsValue bits).bits.length + 7))))))
  refine ⟨totalSteps, result, ?_, ?_, ?_, heh, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [numeratorInitialBits_length] at hcs
    rw [hlen] at hss hsig
    dsimp only [totalSteps]
    omega
  · dsimp only [totalSteps]
    rw [machineSteps_add, hiRun, Option.bind_some, machineSteps_add, hpRun, Option.bind_some,
      machineSteps_add, hcRun, Option.bind_some, machineSteps_add, hspRun, Option.bind_some,
      machineSteps_add, hsRun, Option.bind_some, machineSteps_add, hepRun, Option.bind_some]
    exact heRun
  · change 56 + er.pc = 71
    omega
  · have ho : emitPrep.outputBits = s.outputBits := by
      have hs' : sr.outputRev = cr.outputRev := hso
      have hc' : cr.outputRev = init.outputRev := hco
      exact congrArg List.reverse (hs'.trans (hc'.trans hio))
    have heout' : er.outputBits = emitPrep.outputBits ++
        (List.replicate (lowBitsValue bits).bits.length true ++ false :: (lowBitsValue bits).bits) := heout
    change er.outputBits = _
    rw [heout', ho]
    rw [show lowBitsValue bits = 2 * count + 2 ^ m from numeratorUpdatedBits_value count m]
    simp only [encodeNat, List.append_assoc, List.cons_append, List.nil_append]
  · exact hea.trans (hsa.trans (hca.trans hia))
  · exact hei.trans (hsi.trans (hci.trans hii))
  · exact heq.trans (hsq.trans (hcq.trans hiq))
  · exact hehist.trans (hshist.trans (hchist.trans hihist))
  · intro a hc h16 h17 h18 h19
    exact (hemem a hc).trans ((emitPrepMem a hc).trans (carryOriginal a hc h16 h17 h18 h19))
  · have hw := wordLength_pos N
    have hbase : 32 ≤ N := by omega
    have hb := wordLength_mono (show count.bits.length ≤ N by omega)
    have hmW := wordLength_mono (show m ≤ N by omega)
    have hlenN : bits.length ≤ N := by omega
    have hlenW := wordLength_mono hlenN
    have hbaseW := wordLength_mono hbase
    have hsigW := wordLength_mono (hsig.trans hlenN)
    have hPrep := numeratorCarrySetupCost_le init N (by rw [hi18, hi0]; omega) (by rw [hi16]; omega)
    have hpBound : prep.elapsed ≤ init.elapsed + 154 * wordLength N := by
      change prepElapsed ≤ _
      change prepElapsed ≤ init.elapsed + numeratorCarrySetupCost init + 5 * (3 * wordLength 28) at hpCost
      have hw28 : wordLength 28 = 5 := rfl
      rw [hw28] at hpCost
      omega
    have hcBound : carry.elapsed ≤ prep.elapsed + 200 * (count.bits.length + m + 3) * wordLength N + carrySteps * 18 := by
      change carryElapsed ≤ _
      change carryElapsed ≤ cr.elapsed + carrySteps * (3 * wordLength 33) at hcCost
      have hw33 : wordLength 33 = 6 := rfl
      rw [hw33] at hcCost
      simp only [numeratorInitialBits_length] at hccost
      change cr.elapsed ≤ prep.elapsed + 200 * (count.bits.length + m + 2 + 1) * wordLength N at hccost
      rw [show count.bits.length + m + 2 + 1 = count.bits.length + m + 3 by omega] at hccost
      omega
    have hspBound : scanPrep.elapsed ≤ carry.elapsed + 63 * wordLength N := by
      change scanPrepElapsed ≤ _
      change scanPrepElapsed ≤ carry.elapsed + 25 + wordLength (carry.memory 19) +
        wordLength (carry.memory 16) + 2 * (3 * wordLength 41) at hspCost
      have hw41 : wordLength 41 = 6 := rfl
      rw [hw41, c19, c16] at hspCost
      omega
    have hsBound : scan.elapsed ≤ scanPrep.elapsed + 300 * (count.bits.length + m + 3) * wordLength N + scanSteps * 18 := by
      change scanElapsed ≤ _
      change scanElapsed ≤ sr.elapsed + scanSteps * (3 * wordLength 43) at hsCost
      have hw43 : wordLength 43 = 6 := rfl
      rw [hw43] at hsCost
      change sr.elapsed ≤ scanPrep.elapsed + 300 * (bits.length + 1) * wordLength N at hscost
      rw [hlen, show count.bits.length + m + 2 + 1 = count.bits.length + m + 3 by omega] at hscost
      omega
    have hepBound : emitPrep.elapsed ≤ scan.elapsed + 61 * wordLength N := by
      change emitPrepElapsed ≤ _
      change emitPrepElapsed ≤ scan.elapsed + 23 + wordLength (scan.memory 7) +
        wordLength (scan.memory 16) + 2 * (3 * wordLength 54) at hepCost
      have hw54 : wordLength 54 = 6 := rfl
      rw [hw54, s16] at hepCost
      change scan.memory 7 = (lowBitsValue bits).bits.length at hs7
      rw [hs7] at hepCost
      omega
    have heBound : result.elapsed ≤ emitPrep.elapsed + 300 * ((lowBitsValue bits).bits.length + 1) * wordLength N +
        (10 * (lowBitsValue bits).bits.length + 7) * 18 := by
      change finalElapsed ≤ _
      change finalElapsed ≤ er.elapsed + (10 * (lowBitsValue bits).bits.length + 7) * (3 * wordLength 56) at heCost
      have hw56 : wordLength 56 = 6 := rfl
      rw [hw56] at heCost
      change er.elapsed ≤ emitPrep.elapsed + 300 * ((lowBitsValue bits).bits.length + 1) * wordLength N at hecost
      omega
    apply numeratorOutput_cost_absorb s.elapsed init.elapsed prep.elapsed carry.elapsed scanPrep.elapsed scan.elapsed
      emitPrep.elapsed result.elapsed count.bits.length m carrySteps scanSteps (lowBitsValue bits).bits.length
      (wordLength N) hw hicost hpBound hcBound hspBound hsBound hepBound heBound
    · simpa only [numeratorInitialBits_length] using hcs
    · simpa only [hlen] using hss
    · simpa only [hlen] using hsig

end Autoformalization.ReLUQuadrature
