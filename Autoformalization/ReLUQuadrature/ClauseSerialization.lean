module

public import Autoformalization.ReLUQuadrature.MachineGateEmitterUnary
public import Autoformalization.ReLUQuadrature.GateRecords

/-! Exact clause-body serialization under topological gate extension. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def clauseBits {n : ℕ} (clause : Std.Sat.CNF.Clause (Fin n)) : List Bool :=
  encodeList (fun literal => encodeNat literal.1.val ++ [literal.2]) clause.literals

def formulaBodyBits {n : ℕ} (formula : Std.Sat.CNF (Fin n)) : List Bool :=
  formula.clauses.toList.flatMap clauseBits

theorem clauseBits_relabel_castSucc {n : ℕ} (clause : Std.Sat.CNF.Clause (Fin n)) :
    clauseBits (clause.relabel Fin.castSucc) = clauseBits clause := by
  simp [clauseBits, Std.Sat.CNF.Clause.literals_relabel, encodeList, List.flatMap_map]

theorem formulaBodyBits_relabel_castSucc {n : ℕ} (formula : Std.Sat.CNF (Fin n)) :
    formulaBodyBits (formula.relabel Fin.castSucc) = formulaBodyBits formula := by
  simp [formulaBodyBits, Std.Sat.CNF.relabel, List.flatMap_map, clauseBits_relabel_castSucc]

theorem formulaBodyBits_append {n : ℕ} (left right : Std.Sat.CNF (Fin n)) :
    formulaBodyBits (left ++ right) = formulaBodyBits left ++ formulaBodyBits right := by
  simp [formulaBodyBits, Std.Sat.CNF.Internal.clauses_append, List.flatMap_append]

/-- Literal existing fixed/NOT/AND clause emitters, with the new wire's actual index. -/
def Gate.clauseBits {n : ℕ} : Gate n → List Bool
  | .fixed value => fixedClauseBytes n value
  | .not a => notClauseBytes n a.val
  | .and a b => andClauseBytes n a.val b.val

theorem Gate.clauseBits_eq_formulaBody {n : ℕ} (gate : Gate n) :
    gate.clauseBits = formulaBodyBits gate.toCNF := by
  cases gate with
  | fixed value =>
    simp [clauseBits, formulaBodyBits, Autoformalization.ReLUQuadrature.clauseBits,
      fixedClauseBytes, toCNF, Std.Sat.CNF.add, Std.Sat.CNF.empty,
      Std.Sat.CNF.Clause.literals_add, Std.Sat.CNF.Clause.literals_empty,
      encodeList, List.append_assoc]
  | not a =>
    simp [clauseBits, formulaBodyBits, Autoformalization.ReLUQuadrature.clauseBits,
      notClauseBytes, toCNF, Std.Sat.CNF.add, Std.Sat.CNF.empty,
      Std.Sat.CNF.Clause.literals_add, Std.Sat.CNF.Clause.literals_empty,
      encodeList, List.append_assoc]
  | and a b => exact andClauseBytes_eq_toCNF a b

/-- The complete append-order clause stream, before the declared-variable and clause-count headers. -/
def GateChain.clauseBits {m : ℕ} : {n : ℕ} → GateChain m n → List Bool
  | _, .inputs => []
  | _, .append previous gate => previous.clauseBits ++ gate.clauseBits

theorem GateChain.clauseBits_eq_formulaBody {m n : ℕ} (chain : GateChain m n) :
    chain.clauseBits = formulaBodyBits chain.toCNF := by
  induction chain with
  | inputs => rfl
  | append previous gate ih =>
    rw [clauseBits, toCNF, formulaBodyBits_append, formulaBodyBits_relabel_castSucc,
      ← ih, ← Gate.clauseBits_eq_formulaBody]

theorem CountingCNF.encode_eq_header_body (β : CountingCNF) :
    β.encode = encodeNat β.numVars ++ encodeNat β.formula.clauses.size ++ formulaBodyBits β.formula := by
  simp only [encode, encodeList, formulaBodyBits, Array.length_toList, List.append_assoc]
  rfl

/-- Checked clause serialization advances the new-wire index once per validated record. -/
def serializeClauseRecords : ℕ → List GateRecord → Option (List Bool)
  | _, [] => some []
  | n, r :: rs => do
      let gate ← r.decode n
      let rest ← serializeClauseRecords (n+1) rs
      pure (gate.clauseBits ++ rest)

theorem serializeClauseRecords_append (n : ℕ) (rs tail : List GateRecord) :
    serializeClauseRecords n (rs++tail) = (do
      let first ← serializeClauseRecords n rs
      let second ← serializeClauseRecords (n+rs.length) tail
      pure (first++second)) := by
  induction rs generalizing n with
  | nil => simp [serializeClauseRecords]
  | cons r rs ih =>
    simp only [List.cons_append, serializeClauseRecords, ih, List.length_cons]
    cases hr : r.decode n with
    | none => rfl
    | some gate =>
      cases hs : serializeClauseRecords (n+1) rs with
      | none => rfl
      | some rest =>
        have hn : n+(rs.length+1)=n+1+rs.length := by omega
        rw [hn]
        cases ht : serializeClauseRecords (n+1+rs.length) tail <;> simp [List.append_assoc]

theorem GateChain.serialize_clause_records {m n : ℕ} (chain : GateChain m n) :
    serializeClauseRecords m chain.records = some chain.clauseBits := by
  induction chain with
  | inputs => rfl
  | @append n prior gate ih =>
    rw [records, serializeClauseRecords_append, ih]
    have hn : m+prior.records.length=n := by
      rw [prior.records_length]
      exact prior.wireCount_eq.symm
    rw [hn]
    simp [serializeClauseRecords, clauseBits]

end Autoformalization.ReLUQuadrature
