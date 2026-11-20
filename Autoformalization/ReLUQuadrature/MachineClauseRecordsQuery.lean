module

public import Autoformalization.ReLUQuadrature.MachineClauseRecordsSteps
public import Autoformalization.ReLUQuadrature.MachineGateRecordsOutput

/-! Actual RAM traversal appending full gate-equivalence clauses to the query stream. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Execute all validated records from the real RAM, ending at the loop head with count zero. -/
theorem machineSteps_clauseRecords_iterations (tail : Program) (oracle : Oracle) (frame : MachineState)
    (wire pointer oldKind oldA oldB scratch cost cap : ℕ) (rs : List GateRecord)
    (bytes encoded : List Bool) (hp : 32 ≤ pointer) (hpcap : pointer + 3 * rs.length ≤ cap)
    (hwire : wire + rs.length + 2 ≤ cap)
    (hmem : gateRecordsAt frame.memory pointer rs)
    (hvals : ∀ r ∈ rs, r.kind ≤ cap ∧ r.first ≤ cap ∧ r.second ≤ cap)
    (hencode : serializeClauseRecords wire rs = some encoded) :
    ∃ steps elapsed kind a b finalScratch,
      steps ≤ 40 * rs.length ∧
      machineSteps (clauseRecordsQueryPrefix ++ tail) oracle steps
        (clauseRecordsState frame wire 1 pointer rs.length oldKind oldA oldB scratch cost bytes) =
        some (clauseRecordsState frame (wire + rs.length) 1 (pointer + 3 * rs.length) 0 kind a b finalScratch elapsed
          (bytes ++ encoded)) ∧
      elapsed ≤ cost + 1200 * rs.length * wordLength cap := by
  induction rs generalizing wire pointer oldKind oldA oldB scratch cost bytes encoded with
  | nil =>
    have he : encoded = [] := (Option.some.inj hencode).symm
    subst encoded
    refine ⟨0, cost, oldKind, oldA, oldB, scratch, by simp, ?_, by simp⟩
    simp [machineSteps]
  | cons r rs ih =>
    cases hd : r.decode wire with
    | none => simp [serializeClauseRecords, hd] at hencode
    | some gate =>
      cases ht : serializeClauseRecords (wire + 1) rs with
      | none => simp [serializeClauseRecords, hd, ht] at hencode
      | some rest =>
        have he : gate.clauseBits ++ rest = encoded := by
          simpa [serializeClauseRecords, hd, ht] using hencode
        have hr : r = gate.toRecord := (GateRecord.decode_eq_some_iff r gate).mp hd
        subst r
        rcases hmem with ⟨hk, ha, hb, hmemTail⟩
        have hv := hvals gate.toRecord (by simp)
        obtain ⟨headSteps, headElapsed, hsteps, hrun, hcost⟩ :=
          machineSteps_clauseRecords_one tail oracle frame gate pointer rs.length oldKind oldA oldB
            scratch cost cap bytes hp (by simp only [List.length_cons] at hpcap; omega)
            (by simp only [List.length_cons] at hpcap; omega) (by omega) hv.1 hv.2.1 hv.2.2 hk ha hb
        obtain ⟨restSteps, elapsed, kind, a, b, finalScratch, hrestSteps, hrestRun, hrestCost⟩ :=
          ih (wire + 1) (pointer + 3) (gate.toRecord.kind - 1) gate.toRecord.first gate.toRecord.second
            gate.clauseScratch headElapsed (bytes ++ gate.clauseBits) rest (by omega)
            (by simp only [List.length_cons] at hpcap; omega) (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwire) hmemTail
            (fun r hr => hvals r (by simp [hr])) ht
        refine ⟨headSteps + restSteps, elapsed, kind, a, b, finalScratch, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons]
          rw [machineSteps_add, hrun, Option.bind_some]
          have hptr : pointer + 3 + 3 * rs.length = pointer + 3 * (gate.toRecord :: rs).length := by
            simp only [List.length_cons]
            omega
          simpa only [hptr, List.length_cons, List.append_assoc, he, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrestRun
        · simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_mul]
          omega

/-- The fixed program serializes the supplied typed chain's actual RAM words and exits running. -/
theorem machineSteps_clauseRecords_chain (tail : Program) (oracle : Oracle) (frame : MachineState)
    {m n : ℕ} (chain : GateChain m n) (pointer cap : ℕ) (hp : 32 ≤ pointer)
    (hpcap : pointer + chain.ramWords.length ≤ cap) (hwire : n + 2 ≤ cap)
    (hmem : ∀ i : Fin chain.ramWords.length,
      frame.memory (pointer + i.val) = chain.ramWords[i.val]) :
    ∃ steps elapsed kind a b scratch,
      steps ≤ 40 * chain.gateCount + 2 ∧
      machineSteps (clauseRecordsQueryPrefix ++ tail) oracle steps
        (clauseRecordsEntry frame m pointer chain.gateCount) =
        some (clauseRecordsState frame n 60 (pointer + chain.ramWords.length) 0 kind a b scratch elapsed
          chain.clauseBits) ∧
      elapsed ≤ frame.elapsed + 1200 * chain.gateCount * wordLength cap + 25 := by
  have hstored := gateRecordsAt_of_words frame.memory pointer chain.records hmem
  have hvals : ∀ r ∈ chain.records, r.kind ≤ cap ∧ r.first ≤ cap ∧ r.second ≤ cap := by
    intro r hr
    have hv (v : ℕ) (hvr : v ∈ r.words) : v ≤ cap :=
      (chain.ramWord_le v (List.mem_flatMap.mpr ⟨r, hr, hvr⟩)).trans hwire
    exact ⟨hv r.kind (by simp [GateRecord.words]), hv r.first (by simp [GateRecord.words]),
      hv r.second (by simp [GateRecord.words])⟩
  have hptr : pointer + 3 * chain.records.length ≤ cap := by
    simpa only [GateChain.ramWords_length, GateChain.records_length] using hpcap
  obtain ⟨steps, elapsed, kind, a, b, scratch, hsteps, hrun, hcost⟩ :=
    machineSteps_clauseRecords_iterations tail oracle frame m pointer (frame.memory 15)
      (frame.memory 9) (frame.memory 10) (frame.memory 11) (frame.elapsed + 9) cap chain.records
      [] chain.clauseBits hp hptr (by rw [GateChain.records_length, ← chain.wireCount_eq]; exact hwire) hstored hvals chain.serialize_clause_records
  simp only [GateChain.records_length, List.nil_append] at hsteps hrun hcost
  rw [← chain.ramWords_length, ← chain.wireCount_eq] at hrun
  refine ⟨1 + (steps + 1), elapsed + 16, kind, a, b, scratch, by omega, ?_, by omega⟩
  rw [machineSteps_add, machineSteps_clauseRecords_init, Option.bind_some,
    machineSteps_add, hrun, Option.bind_some, machineSteps_clauseRecords_zero]

/-- Operational chain serialization with all untouched fields explicit and a real logarithmic-address bound.
The RAM precondition is an internal producer obligation, not a source theorem hypothesis. -/
theorem machineSteps_clauseRecords_query_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    {m n : ℕ} (chain : GateChain m n) (pointer cap : ℕ) (hp : 32 ≤ pointer)
    (hpcap : pointer + chain.ramWords.length ≤ cap) (hwire : n + 2 ≤ cap)
    (hmem : ∀ i : Fin chain.ramWords.length,
      frame.memory (pointer + i.val) = chain.ramWords[i.val]) :
    ∃ steps result,
      steps ≤ 40 * chain.gateCount + 2 ∧
      machineSteps (clauseRecordsQueryPrefix ++ tail) oracle steps
        (clauseRecordsEntry frame m pointer chain.gateCount) = some result ∧
      result.pc = 60 ∧ result.halted = false ∧ result.input = frame.input ∧
      result.answer = frame.answer ∧ result.outputRev = frame.outputRev ∧
      result.queriesRev = frame.queriesRev ∧ result.queryRev.reverse = frame.queryRev.reverse ++ chain.clauseBits ∧
      result.memory 8 = n ∧ result.memory 12 = pointer + chain.ramWords.length ∧ result.memory 13 = 0 ∧
      (∀ i, i < 8 ∨ 15 < i → result.memory i = frame.memory i) ∧
      result.elapsed ≤ frame.elapsed + 1200 * chain.gateCount * wordLength cap + 25 := by
  obtain ⟨steps, elapsed, kind, a, b, scratch, hsteps, hrun, hcost⟩ :=
    machineSteps_clauseRecords_chain tail oracle frame chain pointer cap hp hpcap hwire hmem
  refine ⟨steps, _, hsteps, hrun, ?_⟩
  simp [clauseRecordsState]
  constructor
  · intro i hi
    simp only [show i ≠ 8 by omega, show i ≠ 9 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega,
      show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega,
      show i ≠ 15 by omega, ite_false]
  · exact hcost

end Autoformalization.ReLUQuadrature

