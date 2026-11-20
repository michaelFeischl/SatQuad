module

public import Autoformalization.ReLUQuadrature.Counting

/-! Concrete three-natural RAM records and checked serialization of typed circuit gates. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Three actual RAM cells: kind 0/1/2, Boolean-or-left payload, and zero-or-right payload. -/
structure GateRecord where
  kind : ℕ
  first : ℕ
  second : ℕ
  deriving DecidableEq

def GateRecord.words (r : GateRecord) : List ℕ := [r.kind, r.first, r.second]

/-- Reject malformed record lengths rather than supplying default fields. -/
def GateRecord.ofWords : List ℕ → Option GateRecord
  | [kind, first, second] => some ⟨kind, first, second⟩
  | _ => none

/-- The current wire count is checked for both references; unused payloads must be zero. -/
def GateRecord.decode (n : ℕ) (r : GateRecord) : Option (Gate n) :=
  match r.kind with
  | 0 => if r.second = 0 then
      if r.first = 0 then some (.fixed false)
      else if r.first = 1 then some (.fixed true) else none
    else none
  | 1 => if r.second = 0 then
      if h : r.first < n then some (.not ⟨r.first, h⟩) else none
    else none
  | 2 => if ha : r.first < n then
      if hb : r.second < n then some (.and ⟨r.first, ha⟩ ⟨r.second, hb⟩) else none
    else none
  | _ => none

def Gate.toRecord {n : ℕ} : Gate n → GateRecord
  | .fixed value => ⟨0, value.toNat, 0⟩
  | .not a => ⟨1, a.val, 0⟩
  | .and a b => ⟨2, a.val, b.val⟩

@[simp] theorem GateRecord.words_length (r : GateRecord) : r.words.length = 3 := rfl

@[simp] theorem GateRecord.ofWords_words (r : GateRecord) :
    GateRecord.ofWords r.words = some r := by cases r; rfl

@[simp] theorem Gate.decode_toRecord {n : ℕ} (g : Gate n) :
    g.toRecord.decode n = some g := by
  cases g with
  | fixed b => cases b <;> rfl
  | not a => simp [toRecord, GateRecord.decode, a.isLt]
  | and a b => simp [toRecord, GateRecord.decode, a.isLt, b.isLt]

/-- Successful decoding recognizes precisely the canonical three-cell representation. -/
theorem GateRecord.decode_eq_some_iff {n : ℕ} (r : GateRecord) (g : Gate n) :
    r.decode n = some g ↔ r = g.toRecord := by
  constructor
  · intro h
    rcases r with ⟨kind, a, b⟩
    rcases kind with _ | (_ | (_ | kind))
    · by_cases hb : b = 0
      · subst b
        by_cases ha : a = 0
        · subst a
          simp [decode] at h
          cases h
          rfl
        · by_cases hone : a = 1
          · subst a
            simp [decode] at h
            cases h
            rfl
          · simp [decode, ha, hone] at h
      · simp [decode, hb] at h
    · by_cases hb : b = 0
      · subst b
        by_cases ha : a < n
        · simp [decode, ha] at h
          cases h
          rfl
        · simp [decode, ha] at h
      · simp [decode, hb] at h
    · by_cases ha : a < n
      · by_cases hb : b < n
        · simp [decode, ha, hb] at h
          cases h
          rfl
        · simp [decode, ha, hb] at h
      · simp [decode, ha] at h
    · simp [decode] at h
  · rintro rfl
    exact g.decode_toRecord

/-- Both the exact RAM record parsing and checked typed decoding recover the original gate. -/
theorem Gate.decode_record_words {n : ℕ} (g : Gate n) :
    (GateRecord.ofWords g.toRecord.words).bind (GateRecord.decode n) = some g := by
  simp

/-- Serialization is partial: invalid tags, payloads and references have no serialization. -/
def GateRecord.serialize (n : ℕ) (r : GateRecord) : Option (List Bool) :=
  (r.decode n).map Gate.encode

@[simp] theorem Gate.serialize_toRecord {n : ℕ} (g : Gate n) :
    g.toRecord.serialize n = some g.encode := by simp [GateRecord.serialize]

/-- This is the actual 1/2/3 gate-clause contribution, only after validation of the whole record. -/
def GateRecord.clauseContribution (n : ℕ) (r : GateRecord) : Option ℕ := do
  let _ ← r.decode n
  pure (r.kind + 1)

theorem Gate.toRecord_kind_add_one {n : ℕ} (g : Gate n) :
    g.toRecord.kind + 1 = g.toCNF.clauses.size := by
  cases g <;> simp [toRecord, toCNF, Std.Sat.CNF.add, Std.Sat.CNF.empty]

@[simp] theorem Gate.clauseContribution_toRecord {n : ℕ} (g : Gate n) :
    g.toRecord.clauseContribution n = some g.toCNF.clauses.size := by
  simp [GateRecord.clauseContribution, toRecord_kind_add_one]

/-- Append order is the original topological gate order, without wire renumbering. -/
def GateChain.records {m : ℕ} : {n : ℕ} → GateChain m n → List GateRecord
  | _, .inputs => []
  | _, .append prior gate => prior.records ++ [gate.toRecord]

def GateChain.ramWords {m n : ℕ} (chain : GateChain m n) : List ℕ :=
  chain.records.flatMap GateRecord.words

@[simp] theorem GateChain.records_length {m n : ℕ} (chain : GateChain m n) :
    chain.records.length = chain.gateCount := by
  induction chain with
  | inputs => rfl
  | append prior gate ih => simp [records, gateCount, ih]

/-- Every gate occupies precisely three consecutive natural-valued RAM cells. -/
theorem GateChain.ramWords_length {m n : ℕ} (chain : GateChain m n) :
    chain.ramWords.length = 3 * chain.gateCount := by
  induction chain with
  | inputs => rfl
  | append prior gate ih =>
    simp only [ramWords, records, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, GateRecord.words_length, gateCount]
    change prior.ramWords.length + 3 = 3 * (prior.gateCount + 1)
    omega

/-- Traverse RAM records at their real increasing wire counts; any invalid record fails. -/
def serializeGateRecords : ℕ → List GateRecord → Option (List Bool)
  | _, [] => some []
  | n, r :: rs => do
      let head ← r.serialize n
      let rest ← serializeGateRecords (n + 1) rs
      pure (head ++ rest)

/-- A suffix is checked at the wire count after every preceding gate. -/
theorem serializeGateRecords_append (n : ℕ) (rs tail : List GateRecord) :
    serializeGateRecords n (rs ++ tail) = (do
      let first ← serializeGateRecords n rs
      let second ← serializeGateRecords (n + rs.length) tail
      pure (first ++ second)) := by
  induction rs generalizing n with
  | nil => simp [serializeGateRecords]
  | cons r rs ih =>
    simp only [List.cons_append, serializeGateRecords, ih, List.length_cons]
    cases hr : r.serialize n with
    | none => rfl
    | some head =>
      cases hs : serializeGateRecords (n + 1) rs with
      | none => rfl
      | some rest =>
        have hn : n + (rs.length + 1) = n + 1 + rs.length := by omega
        rw [hn]
        cases ht : serializeGateRecords (n + 1 + rs.length) tail <;>
          simp [List.append_assoc]

/-- Checked serialization of the RAM representation is exactly the frozen chain encoding. -/
theorem GateChain.serialize_records {m n : ℕ} (chain : GateChain m n) :
    serializeGateRecords m chain.records = some chain.encode := by
  induction chain with
  | inputs => rfl
  | @append n prior gate ih =>
    rw [records, serializeGateRecords_append, ih]
    have hn : m + prior.records.length = n := by
      rw [prior.records_length]
      exact prior.wireCount_eq.symm
    rw [hn]
    simp [serializeGateRecords, encode]

/-- Group the actual RAM stream into triples; an incomplete final record is rejected. -/
def parseGateRecords : List ℕ → Option (List GateRecord)
  | [] => some []
  | kind :: first :: second :: rest =>
      (parseGateRecords rest).map (fun rs => ⟨kind, first, second⟩ :: rs)
  | _ => none

@[simp] theorem parseGateRecords_words (rs : List GateRecord) :
    parseGateRecords (rs.flatMap GateRecord.words) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r
    simp [GateRecord.words, parseGateRecords, ih]

/-- Checked serialization consumes the flat three-cell layout, without padding malformed records. -/
def serializeGateWords (n : ℕ) (words : List ℕ) : Option (List Bool) :=
  (parseGateRecords words).bind (serializeGateRecords n)

theorem GateChain.serialize_ramWords {m n : ℕ} (chain : GateChain m n) :
    serializeGateWords m chain.ramWords = some chain.encode := by
  simp [serializeGateWords, ramWords, serialize_records]

/-- Total clause count read from the valid typed chain's record tags. -/
def GateChain.recordClauseCount {m n : ℕ} (chain : GateChain m n) : ℕ :=
  (chain.records.map fun r => r.kind + 1).sum

/-- The sum counts the actual full gate equivalences, including constants. -/
theorem GateChain.recordClauseCount_eq {m n : ℕ} (chain : GateChain m n) :
    chain.recordClauseCount = chain.toCNF.clauses.size := by
  induction chain with
  | inputs => rfl
  | append prior gate ih =>
    simp only [recordClauseCount, records, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
      Gate.toRecord_kind_add_one, toCNF, Std.Sat.CNF.Internal.clauses_append, Array.size_append,
      Std.Sat.CNF.relabel, Array.size_map]
    exact congrArg (fun x => x + gate.toCNF.clauses.size) ih

end Autoformalization.ReLUQuadrature
