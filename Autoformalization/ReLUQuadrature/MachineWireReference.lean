module

public import Autoformalization.ReLUQuadrature.SpliceRecords
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize

/-! Literal instruction selection for references inside a fixed circuit template.
Template inputs occupy cells24+i; cell27 stores the initial global wire count.
A later consumer instantiates k and i with a fixed arithmetic-cell template. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def wireReferencePrefix (k dst i : ℕ) : Program :=
  if i < k then [.copy dst (24+i)] else [.literal dst (i-k), .add dst dst 27]

def wireReferenceSteps (k i : ℕ) : ℕ := if i < k then 1 else 2

def wireReferenceCost (k dst i : ℕ) (frame : MachineState) : ℕ :=
  if i < k then 4+wordLength dst+wordLength (24+i)+wordLength (frame.memory (24+i))
  else 13+3*wordLength dst+3*wordLength (i-k)+wordLength (frame.memory 27)

def wireReferenceResult (k dst i : ℕ) (frame : MachineState) : MachineState :=
  { frame.write dst (spliceWireIndex k (frame.memory 27) (fun j => frame.memory (24+j.val)) i) with
    pc := wireReferenceSteps k i
    elapsed := frame.elapsed+wireReferenceCost k dst i frame }

/-- Execute the actual copy or literal-plus-add block from the caller's own register values. -/
theorem machineSteps_wireReference (k dst i : ℕ) (hd : dst ≠ 27) (tail : Program)
    (oracle : Oracle) (frame : MachineState) (hpc : frame.pc=0) (hrun : frame.halted=false) :
    machineSteps (wireReferencePrefix k dst i ++ tail) oracle (wireReferenceSteps k i) frame =
      some (wireReferenceResult k dst i frame) := by
  by_cases hi : i < k
  · simp [wireReferencePrefix, wireReferenceSteps, wireReferenceResult, wireReferenceCost,
      spliceWireIndex, hi, machineSteps, machineStep, MachineState.write,
      instructionCost, Instruction.immediates, hpc, hrun, wordLength]
    omega
  · have h27 : (27 : ℕ) ≠ dst := Ne.symm hd
    simp [wireReferencePrefix, wireReferenceSteps, wireReferenceResult, wireReferenceCost,
      spliceWireIndex, hi, machineSteps, machineStep, MachineState.write,
      instructionCost, Instruction.immediates, hpc, hrun, h27, wordLength, Nat.add_comm]
    constructor
    · funext a
      by_cases ha : a=dst <;> simp [ha]
    · omega

/-- Charged word/address cost; all cap premises are ordinary internal bounds on actual registers. -/
theorem wireReferenceCost_le (k dst i N : ℕ) (frame : MachineState)
    (hd : dst ≤ N) (hi : 24+i ≤ N) (hv : frame.memory (24+i) ≤ N)
    (hb : frame.memory 27 ≤ N) :
    wireReferenceCost k dst i frame ≤ 20*wordLength N := by
  have hdst := wordLength_mono hd
  have hsrc := wordLength_mono hi
  have hval := wordLength_mono hv
  have hbase := wordLength_mono hb
  have hdiff := wordLength_mono (show i-k ≤ N by omega)
  have hp := wordLength_pos N
  unfold wireReferenceCost
  split <;> omega

/-- Offset references never read an input-map cell, so no bound on that unrelated RAM value is needed. -/
theorem wireReferenceCost_le_of_input_bound (k dst i N : ℕ) (frame : MachineState)
    (hd : dst ≤ N) (hi : 24+i ≤ N) (hv : i < k → frame.memory (24+i) ≤ N)
    (hb : frame.memory 27 ≤ N) :
    wireReferenceCost k dst i frame ≤ 20*wordLength N := by
  have hdst := wordLength_mono hd
  have hsrc := wordLength_mono hi
  have hbase := wordLength_mono hb
  have hdiff := wordLength_mono (show i-k ≤ N by omega)
  have hp := wordLength_pos N
  by_cases hik : i < k
  · have hval := wordLength_mono (hv hik)
    simp only [wireReferenceCost, hik, ite_true]
    omega
  · simp only [wireReferenceCost, hik, ite_false]
    omega

theorem wireReferenceResult_frame (k dst i : ℕ) (frame : MachineState) :
    let t := wireReferenceResult k dst i frame
    t.input = frame.input ∧ t.answer = frame.answer ∧ t.outputRev = frame.outputRev ∧
    t.queryRev = frame.queryRev ∧ t.queriesRev = frame.queriesRev ∧
    t.halted = frame.halted ∧
    (∀ a, a ≠ dst → t.memory a = frame.memory a) := by
  simp only [wireReferenceResult, MachineState.write, true_and]
  intro a ha
  simp [ha]

end Autoformalization.ReLUQuadrature
