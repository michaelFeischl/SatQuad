module

public import Autoformalization.ReLUQuadrature.GateRecords
public import Autoformalization.ReLUQuadrature.ExactEvaluationCircuit

/-! Actual RAM gate-record payload bounds for the constructed circuit. -/

public section
namespace Autoformalization.ReLUQuadrature

theorem Gate.record_word_le {n : ℕ} (g : Gate n) (v : ℕ) (hv : v ∈ g.toRecord.words) :
    v ≤ n+2 := by
  cases g with
  | fixed b => cases b <;> simp [toRecord, GateRecord.words] at hv <;> omega
  | not a => simp [toRecord, GateRecord.words] at hv; have := a.isLt; omega
  | and a b => simp [toRecord, GateRecord.words] at hv; have := a.isLt; have := b.isLt; omega

/-- Every gate reference is bounded by the final typed wire count; literal tags also fit. -/
theorem GateChain.ramWord_le {m n : ℕ} (chain : GateChain m n) (v : ℕ)
    (hv : v ∈ chain.ramWords) : v ≤ n+2 := by
  induction chain with
  | inputs => simp [ramWords, records] at hv
  | @append n prior gate ih =>
    simp only [ramWords, records, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append] at hv
    rcases hv with hv | hv
    · have h := ih hv
      omega
    · have h := gate.record_word_le v hv
      omega

namespace Network

theorem evaluationCircuit_ramWords_length_le (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    (Φ.evaluationCircuit m k hk).chain.ramWords.length ≤ 771*Φ.S m := by
  rw [GateChain.ramWords_length]
  have h := Φ.evaluationCircuit_gateCount_le m k hk
  change (Φ.evaluationCircuit m k hk).chain.gateCount ≤ 257*Φ.S m at h
  omega

theorem evaluationCircuit_ramWord_le (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (v : ℕ) (hv : v ∈ (Φ.evaluationCircuit m k hk).chain.ramWords) :
    v ≤ 260*Φ.S m := by
  have h := (Φ.evaluationCircuit m k hk).chain.ramWord_le v hv
  have hw := (Φ.evaluationCircuit m k hk).chain.wireCount_eq
  have hg := Φ.evaluationCircuit_gateCount_le m k hk
  change (Φ.evaluationCircuit m k hk).chain.gateCount ≤ 257*Φ.S m at hg
  have hm := Φ.m_le_S m
  have hs := Φ.S_pos m
  omega

end Network

end Autoformalization.ReLUQuadrature
