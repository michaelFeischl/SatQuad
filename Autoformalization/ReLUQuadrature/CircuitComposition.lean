module

public import Autoformalization.ReLUQuadrature.CircuitEncoding

/-!
# Literal circuit composition and wire substitution

Splicing a gate chain onto a base creates exactly the suffix's gates and
returns the actual positions of all suffix wires. The construction contains
only circuit data; semantic simulation and size accounting are proved below.
-/

public section

namespace Autoformalization.ReLUQuadrature

namespace Gate

/-- Substitute existing wire references in a gate without changing its operation. -/
@[expose] def relabel {n p : ℕ} (wiring : Fin n → Fin p) : Gate n → Gate p
  | .fixed value => .fixed value
  | .not wire => .not (wiring wire)
  | .and left right => .and (wiring left) (wiring right)

theorem eval_relabel {n p : ℕ} (g : Gate n) (wiring : Fin n → Fin p)
    (assignment : Fin p → Bool) :
    (g.relabel wiring).eval assignment = g.eval (fun i => assignment (wiring i)) := by
  cases g <;> rfl

end Gate

namespace GateChain

/-- Append a suffix chain using the supplied input wiring and return all suffix wire positions. -/
@[expose] def splice {m n k : ℕ} (base : GateChain m n) :
    {l : ℕ} → (suffix : GateChain k l) → (Fin k → Fin n) →
      GateChain m (n + suffix.gateCount) × (Fin l → Fin (n + suffix.gateCount))
  | _, .inputs, wiring => (base, wiring)
  | _, .append previous gate, wiring =>
      let priorResult := base.splice previous wiring
      (priorResult.1.append (gate.relabel priorResult.2),
        Fin.lastCases (Fin.last _) (fun i => (priorResult.2 i).castSucc))

/-- Splicing creates exactly one new gate for each gate in the suffix. -/
theorem splice_gateCount {m n k l : ℕ} (base : GateChain m n)
    (suffix : GateChain k l) (wiring : Fin k → Fin n) :
    (base.splice suffix wiring).1.gateCount = base.gateCount + suffix.gateCount := by
  induction suffix with
  | inputs => rfl
  | append previous gate ih =>
      change (base.splice previous wiring).1.gateCount + 1 =
        base.gateCount + (previous.gateCount + 1)
      rw [ih, Nat.add_assoc]

/-- The appended circuit preserves every pre-existing base wire. -/
theorem splice_eval_base {m n k l : ℕ} (base : GateChain m n)
    (suffix : GateChain k l) (wiring : Fin k → Fin n)
    (input : Fin m → Bool) (i : Fin n) :
    (base.splice suffix wiring).1.eval input (i.castAdd suffix.gateCount) =
      base.eval input i := by
  induction suffix with
  | inputs => rfl
  | append previous gate ih =>
      change ((base.splice previous wiring).1.append
        (gate.relabel (base.splice previous wiring).2)).eval input
          ((i.castAdd previous.gateCount).castSucc) = _
      rw [eval_append_castSucc]
      exact ih

/-- Every suffix wire has its original value after substituting the actual base input wires. -/
theorem splice_eval_suffix {m n k l : ℕ} (base : GateChain m n)
    (suffix : GateChain k l) (wiring : Fin k → Fin n)
    (input : Fin m → Bool) (i : Fin l) :
    (base.splice suffix wiring).1.eval input ((base.splice suffix wiring).2 i) =
      suffix.eval (fun j => base.eval input (wiring j)) i := by
  induction suffix with
  | inputs => rfl
  | @append l previous gate ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [splice, gateCount, Fin.lastCases_last]
        change ((base.splice previous wiring).1.append
          (gate.relabel (base.splice previous wiring).2)).eval input
          (Fin.last (n + previous.gateCount)) =
          (previous.append gate).eval (fun j => base.eval input (wiring j)) (Fin.last l)
        rw [eval_append_last, eval_append_last, Gate.eval_relabel]
        apply congrArg gate.eval
        funext j
        exact ih j
      · dsimp only [splice, gateCount]
        rw [Fin.lastCases_castSucc, eval_append_castSucc, eval_append_castSucc]
        exact ih j

end GateChain

namespace BooleanCircuit

/-- A circuit that only selects or repeats primary input wires has no gates. -/
@[expose] def project {m k : ℕ} (outputs : Fin k → Fin m) : BooleanCircuit m k where
  wires := m
  chain := .inputs
  outputs := outputs

theorem eval_project {m k : ℕ} (outputs : Fin k → Fin m) (input : Fin m → Bool)
    (i : Fin k) : (project outputs).eval input i = input (outputs i) := rfl

theorem project_gateCount {m k : ℕ} (outputs : Fin k → Fin m) :
    (project outputs).gateCount = 0 := rfl

/-- A single literal gate after the primary input wires. -/
@[expose] def ofGate {m : ℕ} (gate : Gate m) : BooleanCircuit m 1 where
  wires := m + 1
  chain := GateChain.inputs.append gate
  outputs := fun _ => Fin.last m

theorem eval_ofGate {m : ℕ} (gate : Gate m) (input : Fin m → Bool) (i : Fin 1) :
    (ofGate gate).eval input i = gate.eval input :=
  GateChain.eval_append_last .inputs gate input

theorem ofGate_gateCount {m : ℕ} (gate : Gate m) : (ofGate gate).gateCount = 1 := rfl

/-- Connect all inner output wires to the outer circuit's primary inputs. -/
@[expose] def compose {m k l : ℕ} (outer : BooleanCircuit k l)
    (inner : BooleanCircuit m k) : BooleanCircuit m l where
  wires := inner.wires + outer.chain.gateCount
  chain := (inner.chain.splice outer.chain inner.outputs).1
  outputs := fun i => (inner.chain.splice outer.chain inner.outputs).2 (outer.outputs i)

theorem eval_compose {m k l : ℕ} (outer : BooleanCircuit k l)
    (inner : BooleanCircuit m k) (input : Fin m → Bool) :
    (outer.compose inner).eval input = outer.eval (inner.eval input) := by
  funext i
  exact GateChain.splice_eval_suffix inner.chain outer.chain inner.outputs input (outer.outputs i)

/-- Composition counts both circuits' actual gates, with no extra wiring gates. -/
theorem compose_gateCount {m k l : ℕ} (outer : BooleanCircuit k l)
    (inner : BooleanCircuit m k) :
    (outer.compose inner).gateCount = inner.gateCount + outer.gateCount :=
  GateChain.splice_gateCount inner.chain outer.chain inner.outputs

end BooleanCircuit

end Autoformalization.ReLUQuadrature
