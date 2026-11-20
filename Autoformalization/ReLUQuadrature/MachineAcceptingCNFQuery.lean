module

public import Autoformalization.ReLUQuadrature.MachineAcceptingCNFQuerySteps

import Mathlib.Tactic.Linarith

/-! Actual full accepting-CNF query emission from explicitly prepared gate-record RAM. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_acceptingCNF_count (tail : Program) (oracle : Oracle) (s : MachineState)
    {m n : ℕ} (chain : GateChain m n) (pointer cap : ℕ)
    (hpc : s.pc = 2) (hh : s.halted = false)
    (hpreg : s.memory 5 = pointer) (hgreg : s.memory 6 = chain.gateCount)
    (hp : 32 ≤ pointer) (hcap : pointer + chain.ramWords.length ≤ cap)
    (hmem : ∀ i : Fin chain.ramWords.length, s.memory (pointer + i.val) = chain.ramWords[i.val]) :
    ∃ result,
      machineSteps (acceptingCNFQueryPrefix ++ tail) oracle (7 * chain.gateCount + 4) s = some result ∧
      result.pc = 12 ∧ result.halted = false ∧ result.memory 4 = chain.toCNF.clauses.size ∧
      result.input = s.input ∧ result.answer = s.answer ∧ result.outputRev = s.outputRev ∧
      result.queryRev = s.queryRev ∧ result.queriesRev = s.queriesRev ∧
      (∀ a, a < 4 ∨ 9 < a → result.memory a = s.memory a) ∧
      result.elapsed ≤ s.elapsed + 200 * chain.gateCount * wordLength cap +
        (7 * chain.gateCount + 4) * 6 + 45 := by
  let localStart := {s with pc := 0}
  obtain ⟨r, hrun, rpc, rh, rcount, _, _, rin, ra, ro, rq, rhist, rmem, rcost⟩ :=
    machineSteps_clauseCount_spec [] oracle localStart chain pointer cap hp hcap hmem
  have he := clauseCountEntry_eq localStart pointer chain.gateCount rfl hh hpreg hgreg
  simp only [List.append_nil, he] at hrun
  let suffix := acceptingCNFHeaderInstructions ++ relocateProgram 19 clauseRecordsQueryPrefix ++
    acceptingCNFAssertionInstructions ++ tail
  obtain ⟨elapsed, hglobal, hcost⟩ := machineSteps_relocate acceptingCNFSetupInstructions
    clauseCountPrefix suffix 2 rfl oracle (7 * chain.gateCount + 4) localStart r hrun s.elapsed
  rw [acceptingCNF_relocate_entry s 2 hpc] at hglobal
  refine ⟨r.relocate 2 elapsed, ?_, ?_, rh, rcount, rin, ra, ro, rq, rhist, rmem, ?_⟩
  · simpa only [suffix, acceptingCNFQueryPrefix, List.append_assoc] using hglobal
  · change 2 + r.pc = 12
    omega
  · change elapsed + s.elapsed ≤ s.elapsed + r.elapsed +
      (7 * chain.gateCount + 4) * (3 * wordLength 2) at hcost
    change r.elapsed ≤ s.elapsed + 200 * chain.gateCount * wordLength cap + 45 at rcost
    have hw : wordLength 2 = 2 := rfl
    rw [hw] at hcost
    change elapsed ≤ _
    omega

theorem machineSteps_acceptingCNF_header_at (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 12) (hh : s.halted = false) :
    ∃ elapsed,
      machineSteps (acceptingCNFQueryPrefix ++ tail) oracle 7 s =
        some ((acceptingCNFHeaderResult {s with pc := 0}).relocate 12 elapsed) ∧
      elapsed ≤ s.elapsed + acceptingCNFHeaderCost s + 84 := by
  let pre := acceptingCNFSetupInstructions ++ relocateProgram 2 clauseCountPrefix
  let suffix := relocateProgram 19 clauseRecordsQueryPrefix ++ acceptingCNFAssertionInstructions ++ tail
  have hlocal := machineSteps_acceptingCNF_header [] oracle {s with pc := 0} rfl hh
  simp only [List.append_nil] at hlocal
  obtain ⟨elapsed, hrun, hcost⟩ := machineSteps_relocate pre acceptingCNFHeaderInstructions suffix
    12 (by decide) oracle 7 {s with pc := 0} _ hlocal s.elapsed
  rw [acceptingCNF_relocate_entry s 12 hpc] at hrun
  refine ⟨elapsed, ?_, ?_⟩
  · have hr : relocateProgram 12 acceptingCNFHeaderInstructions = acceptingCNFHeaderInstructions := rfl
    simpa only [pre, suffix, hr, acceptingCNFQueryPrefix, List.append_assoc] using hrun
  · change elapsed + s.elapsed ≤ s.elapsed + (s.elapsed + acceptingCNFHeaderCost s) +
      7 * (3 * wordLength 12) at hcost
    have hw : wordLength 12 = 4 := rfl
    rw [hw] at hcost
    omega

private theorem acceptingBodyEntry_eq (s : MachineState) (wire pointer count : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hw : s.memory 8 = wire)
    (hp : s.memory 12 = pointer) (hc : s.memory 13 = count) :
    clauseRecordsEntry s wire pointer count = s := by
  cases s
  simp_all [clauseRecordsEntry]
  funext a
  by_cases h8 : a = 8 <;> by_cases h12 : a = 12 <;> by_cases h13 : a = 13 <;> simp_all

theorem machineSteps_acceptingCNF_body (tail : Program) (oracle : Oracle) (s : MachineState)
    {m n : ℕ} (chain : GateChain m n) (pointer cap : ℕ)
    (hpc : s.pc = 19) (hh : s.halted = false)
    (hwreg : s.memory 8 = m) (hpreg : s.memory 12 = pointer) (hgreg : s.memory 13 = chain.gateCount)
    (hp : 32 ≤ pointer) (hcap : pointer + chain.ramWords.length ≤ cap) (hwire : n + 2 ≤ cap)
    (hmem : ∀ i : Fin chain.ramWords.length, s.memory (pointer + i.val) = chain.ramWords[i.val]) :
    ∃ steps result,
      steps ≤ 40 * chain.gateCount + 2 ∧
      machineSteps (acceptingCNFQueryPrefix ++ tail) oracle steps s = some result ∧
      result.pc = 79 ∧ result.halted = false ∧
      result.input = s.input ∧ result.answer = s.answer ∧ result.outputRev = s.outputRev ∧
      result.queryRev.reverse = s.queryRev.reverse ++ chain.clauseBits ∧ result.queriesRev = s.queriesRev ∧
      (∀ a, a < 8 ∨ 15 < a → result.memory a = s.memory a) ∧
      result.elapsed ≤ s.elapsed + 1200 * chain.gateCount * wordLength cap + steps * 15 + 25 := by
  let localStart := {s with pc := 0}
  obtain ⟨steps, r, hs, hrun, rpc, rh, rin, ra, ro, rhist, rq, _, _, _, rmem, rcost⟩ :=
    machineSteps_clauseRecords_query_spec [] oracle localStart chain pointer cap hp hcap hwire hmem
  have he := acceptingBodyEntry_eq localStart m pointer chain.gateCount rfl hh hwreg hpreg hgreg
  simp only [List.append_nil, he] at hrun
  let pre := acceptingCNFSetupInstructions ++ relocateProgram 2 clauseCountPrefix ++ acceptingCNFHeaderInstructions
  let suffix := acceptingCNFAssertionInstructions ++ tail
  obtain ⟨elapsed, hglobal, hcost⟩ := machineSteps_relocate pre clauseRecordsQueryPrefix suffix
    19 (by decide) oracle steps localStart r hrun s.elapsed
  rw [acceptingCNF_relocate_entry s 19 hpc] at hglobal
  refine ⟨steps, r.relocate 19 elapsed, hs, ?_, ?_, rh, rin, ra, ro, rq, rhist, rmem, ?_⟩
  · simpa only [pre, suffix, acceptingCNFQueryPrefix, List.append_assoc] using hglobal
  · change 19 + r.pc = 79
    omega
  · change elapsed + s.elapsed ≤ s.elapsed + r.elapsed + steps * (3 * wordLength 19) at hcost
    change r.elapsed ≤ s.elapsed + 1200 * chain.gateCount * wordLength cap + 25 at rcost
    have hw : wordLength 19 = 5 := rfl
    rw [hw] at hcost
    change elapsed ≤ _
    omega

theorem machineSteps_acceptingCNF_assertion_at (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 79) (hh : s.halted = false) :
    ∃ elapsed,
      machineSteps (acceptingCNFQueryPrefix ++ tail) oracle 4 s =
        some ((acceptingCNFAssertionResult {s with pc := 0}).relocate 79 elapsed) ∧
      elapsed ≤ s.elapsed + 128 + 2 * (s.memory 20).bits.length + wordLength (s.memory 20) := by
  let pre := acceptingCNFSetupInstructions ++ relocateProgram 2 clauseCountPrefix ++
    acceptingCNFHeaderInstructions ++ relocateProgram 19 clauseRecordsQueryPrefix
  have hlocal := machineSteps_acceptingCNF_assertion [] oracle {s with pc := 0} rfl hh
  simp only [List.append_nil] at hlocal
  obtain ⟨elapsed, hrun, hcost⟩ := machineSteps_relocate pre acceptingCNFAssertionInstructions tail
    79 (by decide) oracle 4 {s with pc := 0} _ hlocal s.elapsed
  rw [acceptingCNF_relocate_entry s 79 hpc] at hrun
  refine ⟨elapsed, ?_, ?_⟩
  · have hr : relocateProgram 79 acceptingCNFAssertionInstructions = acceptingCNFAssertionInstructions := rfl
    simpa only [pre, hr, acceptingCNFQueryPrefix, List.append_assoc] using hrun
  · change elapsed + s.elapsed ≤ s.elapsed +
      (s.elapsed + 44 + 2 * (s.memory 20).bits.length + wordLength (s.memory 20)) +
      4 * (3 * wordLength 79) at hcost
    have hw : wordLength 79 = 7 := rfl
    rw [hw] at hcost
    omega

theorem acceptingCNF_encode_header_body_assertion {m : ℕ} (c : BooleanCircuit m 1) :
    c.acceptingCNF.encode = encodeNat c.wires ++ encodeNat (c.chain.toCNF.clauses.size + 1) ++
      formulaBodyBits c.chain.toCNF ++ (encodeNat 1 ++ encodeNat (c.outputs 0).val ++ [true]) := by
  simp [BooleanCircuit.acceptingCNF, CountingCNF.encode, encodeList, formulaBodyBits,
    Std.Sat.CNF.add, Array.toList_push, Std.Sat.CNF.Clause.literals_add,
    Std.Sat.CNF.Clause.literals_empty, List.append_assoc]
  rfl

private theorem acceptingCNF_cost_absorb (start setup counted header body finish steps G W : ℕ)
    (hw : 0 < W) (hs : setup ≤ start + 27 * W)
    (hc : counted ≤ setup + 200 * G * W + (7 * G + 4) * 6 + 45)
    (hh : header ≤ counted + 105 * W + 84)
    (hb : body ≤ header + 1200 * G * W + steps * 15 + 25)
    (hf : finish ≤ body + 131 * W) (hn : steps ≤ 40 * G + 2) :
    finish ≤ start + 4000 * (G + 1) * W := by
  have hGW := Nat.le_mul_of_pos_right G hw
  nlinarith only [hw, hs, hc, hh, hb, hf, hn, hGW]

/-- Full actual accepting-CNF query, with prepared metadata and RAM explicitly required.
The prefix appends to the existing query; it neither clears it nor calls the oracle. -/
theorem machineSteps_acceptingCNF_query (tail : Program) (oracle : Oracle) (s : MachineState)
    {m : ℕ} (c : BooleanCircuit m 1) (pointer cap : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hm : s.memory 16 = m) (hn : s.memory 17 = c.wires)
    (hg : s.memory 18 = c.gateCount) (hpreg : s.memory 19 = pointer)
    (hout : s.memory 20 = (c.outputs 0).val)
    (hp : 32 ≤ pointer) (hcap : pointer + c.chain.ramWords.length ≤ cap)
    (hwire : c.wires + 2 ≤ cap)
    (hmem : ∀ i : Fin c.chain.ramWords.length, s.memory (pointer + i.val) = c.chain.ramWords[i.val]) :
    ∃ steps result,
      steps ≤ 47 * c.gateCount + 19 ∧
      machineSteps (acceptingCNFQueryPrefix ++ tail) oracle steps s = some result ∧
      result.pc = 83 ∧ result.halted = false ∧
      result.queryRev.reverse = s.queryRev.reverse ++ c.acceptingCNF.encode ∧
      result.input = s.input ∧ result.answer = s.answer ∧ result.outputRev = s.outputRev ∧
      result.queriesRev = s.queriesRev ∧
      (∀ a, a < 4 ∨ 15 < a → result.memory a = s.memory a) ∧
      result.elapsed ≤ s.elapsed + 4000 * (c.gateCount + 1) * wordLength cap := by
  let setup := acceptingCNFSetupResult s
  have hsetup : machineSteps (acceptingCNFQueryPrefix ++ tail) oracle 2 s = some setup := by
    simpa only [acceptingCNFQueryPrefix, List.append_assoc] using
      machineSteps_acceptingCNF_setup (relocateProgram 2 clauseCountPrefix ++
        acceptingCNFHeaderInstructions ++ relocateProgram 19 clauseRecordsQueryPrefix ++
        acceptingCNFAssertionInstructions ++ tail) oracle s hpc hh
  have setupKeep (a : ℕ) (ha : a < 4 ∨ 15 < a) : setup.memory a = s.memory a :=
    acceptingCNFSetupResult_memory s a (by omega) (by omega)
  have hsetup5 : setup.memory 5 = pointer := by simp [setup, acceptingCNFSetupResult, MachineState.write, hpreg]
  have hsetup6 : setup.memory 6 = c.gateCount := by simp [setup, acceptingCNFSetupResult, MachineState.write, hg]
  obtain ⟨counted, hcountRun, hcountPC, hcountH, hcountQ, hcountI, hcountA, hcountO,
      hcountQuery, hcountHist, hcountMem, hcountCost⟩ :=
    machineSteps_acceptingCNF_count tail oracle setup c.chain pointer cap rfl rfl hsetup5 hsetup6 hp hcap
      (fun i => (setupKeep _ (Or.inr (by omega))).trans (hmem i))
  have countKeep (a : ℕ) (ha : a < 4 ∨ 15 < a) : counted.memory a = s.memory a :=
    (hcountMem a (by omega)).trans (setupKeep a ha)
  have cm : counted.memory 16 = m := (countKeep 16 (by decide)).trans hm
  have cn : counted.memory 17 = c.wires := (countKeep 17 (by decide)).trans hn
  have cg : counted.memory 18 = c.gateCount := (countKeep 18 (by decide)).trans hg
  have cp : counted.memory 19 = pointer := (countKeep 19 (by decide)).trans hpreg
  obtain ⟨headerElapsed, hheaderRun, hheaderCost⟩ :=
    machineSteps_acceptingCNF_header_at tail oracle counted hcountPC hcountH
  let header := (acceptingCNFHeaderResult {counted with pc := 0}).relocate 12 headerElapsed
  have headerKeep (a : ℕ) (ha : a < 4 ∨ 15 < a) : header.memory a = s.memory a :=
    (acceptingCNFHeaderResult_memory {counted with pc := 0} a ha).trans (countKeep a ha)
  have hw8 : header.memory 8 = m := by
    simp [header, MachineState.relocate, acceptingCNFHeaderResult, MachineState.write, cm]
  have hp12 : header.memory 12 = pointer := by
    simp [header, MachineState.relocate, acceptingCNFHeaderResult, MachineState.write, cp]
  have hg13 : header.memory 13 = c.gateCount := by
    simp [header, MachineState.relocate, acceptingCNFHeaderResult, MachineState.write, cg]
  obtain ⟨bodySteps, body, hbodySteps, hbodyRun, hbodyPC, hbodyH, hbodyI, hbodyA, hbodyO,
      hbodyQuery, hbodyHist, hbodyMem, hbodyCost⟩ :=
    machineSteps_acceptingCNF_body tail oracle header c.chain pointer cap rfl rfl hw8 hp12 hg13 hp hcap hwire
      (fun i => (headerKeep _ (Or.inr (by omega))).trans (hmem i))
  have bodyKeep (a : ℕ) (ha : a < 4 ∨ 15 < a) : body.memory a = s.memory a :=
    (hbodyMem a (by omega)).trans (headerKeep a ha)
  have bo : body.memory 20 = (c.outputs 0).val := (bodyKeep 20 (by decide)).trans hout
  obtain ⟨finalElapsed, hfinalRun, hfinalCost⟩ :=
    machineSteps_acceptingCNF_assertion_at tail oracle body hbodyPC hbodyH
  let result := (acceptingCNFAssertionResult {body with pc := 0}).relocate 79 finalElapsed
  change bodySteps ≤ 40 * c.gateCount + 2 at hbodySteps
  change machineSteps (acceptingCNFQueryPrefix ++ tail) oracle (7 * c.gateCount + 4) setup = some counted at hcountRun
  refine ⟨2 + ((7 * c.gateCount + 4) + (7 + (bodySteps + 4))), result, by omega, ?_, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [machineSteps_add, hsetup, Option.bind_some, machineSteps_add, hcountRun,
      Option.bind_some, machineSteps_add, hheaderRun, Option.bind_some,
      machineSteps_add, hbodyRun, Option.bind_some]
    exact hfinalRun
  · have headerQuery : header.queryRev.reverse = s.queryRev.reverse ++
        (encodeNat c.wires ++ encodeNat (c.chain.toCNF.clauses.size + 1)) := by
      simp only [header, MachineState.relocate, acceptingCNFHeaderResult, List.reverse_append,
        List.reverse_reverse, cn, hcountQ, hcountQuery, setup, acceptingCNFSetupResult,
        MachineState.write]
    simp only [result, MachineState.relocate, acceptingCNFAssertionResult, List.reverse_append,
      List.reverse_reverse, bo, hbodyQuery, headerQuery, GateChain.clauseBits_eq_formulaBody,
      acceptingCNF_encode_header_body_assertion, List.append_assoc]
  · exact hbodyI.trans hcountI
  · exact hbodyA.trans hcountA
  · exact hbodyO.trans hcountO
  · exact hbodyHist.trans hcountHist
  · intro a ha
    exact (acceptingCNFAssertionResult_memory {body with pc := 0} a (by omega)).trans (bodyKeep a ha)
  · have hptr : pointer ≤ cap := by omega
    have hlen := c.chain.ramWords_length
    have hG : c.gateCount ≤ cap := by change c.chain.gateCount ≤ cap; omega
    have hM : m ≤ cap := by have := c.chain.wireCount_eq; omega
    have hN : c.wires ≤ cap := by omega
    have hQ : counted.memory 4 + 1 ≤ cap := by
      have hq := c.chain.toCNF_numClauses_le
      rw [hcountQ]
      omega
    have hheaderBound := acceptingCNFHeaderCost_le counted cap hQ (cn ▸ hN)
      (cp ▸ hptr) (cg ▸ hG) (cm ▸ hM)
    have hsetupBound : setup.elapsed ≤ s.elapsed + 27 * wordLength cap := by
      have hw := wordLength_pos cap
      have hwp := wordLength_mono hptr
      have hwg := wordLength_mono hG
      change s.elapsed + 25 + wordLength (s.memory 19) + wordLength (s.memory 18) ≤ _
      rw [hpreg, hg]
      omega
    have hheaderBound' : header.elapsed ≤ counted.elapsed + 105 * wordLength cap + 84 := by
      change headerElapsed ≤ _
      omega
    have hOut : (c.outputs 0).val ≤ cap := (Nat.le_of_lt (c.outputs 0).isLt).trans hN
    have hwOut := wordLength_mono hOut
    have hbOut := bits_length_le_wordLength_of_le hOut
    have hw := wordLength_pos cap
    have hfinalBound : result.elapsed ≤ body.elapsed + 131 * wordLength cap := by
      change finalElapsed ≤ _
      rw [bo] at hfinalCost
      omega
    exact acceptingCNF_cost_absorb s.elapsed setup.elapsed counted.elapsed header.elapsed body.elapsed
      result.elapsed bodySteps c.gateCount (wordLength cap) hw hsetupBound hcountCost
      hheaderBound' hbodyCost hfinalBound hbodySteps

end Autoformalization.ReLUQuadrature
