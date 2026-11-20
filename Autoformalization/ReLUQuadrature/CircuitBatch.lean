module

public import Autoformalization.ReLUQuadrature.ParallelCircuit
public import Autoformalization.ReLUQuadrature.SumCircuit

/-! A finite family of circuits on shared inputs, with word-major output blocks. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- Prepend one B-bit output block, sharing all original primary inputs. -/
def batchCons {m n B : ℕ} (head : BooleanCircuit m B) (tail : BooleanCircuit m (n * B)) :
    BooleanCircuit m ((n + 1) * B) where
  wires := (head.parallel tail).wires
  chain := (head.parallel tail).chain
  outputs := fun out => (head.parallel tail).outputs
    (Fin.cases ((finProdFinEquiv.symm out).2.castAdd (n * B))
      (fun i => (wordWire i (finProdFinEquiv.symm out).2).natAdd B)
      (finProdFinEquiv.symm out).1)

theorem eval_batchCons_zero {m n B : ℕ} (head : BooleanCircuit m B)
    (tail : BooleanCircuit m (n * B)) (input : Fin m → Bool) (j : Fin B) :
    (batchCons head tail).eval input (wordWire 0 j) = head.eval input j := by
  change (head.parallel tail).eval input _ = _
  simp only [wordWire, Equiv.symm_apply_apply, Fin.cases_zero]
  exact head.eval_parallel_left tail input j

theorem eval_batchCons_succ {m n B : ℕ} (head : BooleanCircuit m B)
    (tail : BooleanCircuit m (n * B)) (input : Fin m → Bool) (i : Fin n) (j : Fin B) :
    (batchCons head tail).eval input (wordWire i.succ j) = tail.eval input (wordWire i j) := by
  change (head.parallel tail).eval input _ = _
  simp only [wordWire, Equiv.symm_apply_apply, Fin.cases_succ]
  exact head.eval_parallel_right tail input (wordWire i j)

theorem batchCons_gateCount {m n B : ℕ} (head : BooleanCircuit m B)
    (tail : BooleanCircuit m (n * B)) :
    (batchCons head tail).gateCount = head.gateCount + tail.gateCount :=
  head.parallel_gateCount tail

/-- Combine a literal finite family with disjoint appended gate chains and shared inputs. -/
def batch (m B : ℕ) : (n : ℕ) → (Fin n → BooleanCircuit m B) → BooleanCircuit m (n * B)
  | 0, _ => project (fun i => (Fin.cast (Nat.zero_mul B) i).elim0)
  | n + 1, circuits => batchCons (circuits 0) (batch m B n (fun i => circuits i.succ))

/-- Every canonical word block equals the corresponding original circuit's complete output. -/
theorem eval_batch_word (m B n : ℕ) (circuits : Fin n → BooleanCircuit m B)
    (input : Fin m → Bool) (i : Fin n) :
    inputWord ((batch m B n circuits).eval input) i = (circuits i).eval input := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun q => ?_) i
    · funext j
      exact eval_batchCons_zero (circuits 0) (batch m B n (fun q => circuits q.succ)) input j
    · funext j
      change (batchCons (circuits 0) (batch m B n (fun q => circuits q.succ))).eval input
        (wordWire q.succ j) = _
      rw [eval_batchCons_succ]
      exact congrFun (ih (fun q => circuits q.succ) q) j

/-- Pointwise form at the canonical word-major wire index. -/
theorem eval_batch (m B n : ℕ) (circuits : Fin n → BooleanCircuit m B)
    (input : Fin m → Bool) (i : Fin n) (j : Fin B) :
    (batch m B n circuits).eval input (wordWire i j) = (circuits i).eval input j :=
  congrFun (eval_batch_word m B n circuits input i) j

/-- No gates beyond the given family's actual gates are introduced. -/
theorem batch_gateCount (m B n : ℕ) (circuits : Fin n → BooleanCircuit m B) :
    (batch m B n circuits).gateCount = ∑ i, (circuits i).gateCount := by
  induction n with
  | zero => simp only [batch, project_gateCount, Fin.sum_univ_zero]
  | succ n ih =>
    change (batchCons (circuits 0) (batch m B n (fun i => circuits i.succ))).gateCount = _
    rw [batchCons_gateCount, ih, Fin.sum_univ_succ]

end Autoformalization.ReLUQuadrature.BooleanCircuit
