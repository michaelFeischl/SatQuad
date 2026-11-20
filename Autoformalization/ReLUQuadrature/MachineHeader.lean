module

public import Autoformalization.ReLUQuadrature.MachineExecution
public import Autoformalization.ReLUQuadrature.EncodingSize
public import Autoformalization.ReLUQuadrature.ResourceBounds

/-! Actual parsing of the four canonical problem-header words, with a preserved machine frame. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Registers 0,1,2,3 receive the source fields m,k,p,f, respectively. -/
def headerInstructions : Program :=
  [.readNatInput 0, .readNatInput 1, .readNatInput 2, .readNatInput 3]

def headerReadCost (m k p f : ℕ) : ℕ :=
  28 + 2 * (m.bits.length + k.bits.length + p.bits.length + f.bits.length) +
    wordLength m + wordLength k + wordLength p + wordLength f

def headerInputState (frame : MachineState) (m k p f : ℕ) (suffix : List Bool) : MachineState :=
  { frame with
    pc := 0
    input := encodeNat m ++ encodeNat k ++ encodeNat p ++ encodeNat f ++ suffix
    halted := false }

def headerOutputState (frame : MachineState) (m k p f : ℕ) (suffix : List Bool) : MachineState :=
  { frame with
    pc := 4
    memory := fun a => if a = 3 then f else if a = 2 then p else
      if a = 1 then k else if a = 0 then m else frame.memory a
    input := suffix
    elapsed := frame.elapsed + headerReadCost m k p f
    halted := false }

/-- Four literal reads leave the rest of the program and every non-header state field untouched. -/
theorem machineSteps_header (tail : Program) (oracle : Oracle) (frame : MachineState)
    (m k p f : ℕ) (suffix : List Bool) :
    machineSteps (headerInstructions ++ tail) oracle 4
      (headerInputState frame m k p f suffix) =
      some (headerOutputState frame m k p f suffix) := by
  simp [machineSteps, machineStep, headerInstructions, headerInputState, headerOutputState,
    MachineState.write, instructionCost, Instruction.immediates, machineReadCost,
    headerReadCost, wordLength, List.append_assoc]
  omega

theorem headerReadCost_le (m k p f N : ℕ)
    (hm : m ≤ N) (hk : k ≤ N) (hp : p ≤ N) (hf : f ≤ N) :
    headerReadCost m k p f ≤ 40 * wordLength N := by
  have hmb := bits_length_le_wordLength_of_le hm
  have hkb := bits_length_le_wordLength_of_le hk
  have hpb := bits_length_le_wordLength_of_le hp
  have hfb := bits_length_le_wordLength_of_le hf
  have hw (a : ℕ) (ha : a ≤ N) : wordLength a ≤ wordLength N := by
    simp only [wordLength, Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right ha) 1
  have hmw := hw m hm
  have hkw := hw k hk
  have hpw := hw p hp
  have hfw := hw f hf
  have hW := wordLength_pos N
  unfold headerReadCost
  omega

theorem Network.p_le_S (Φ : Network) (m : ℕ) : (Φ.p : ℕ) ≤ Φ.S m := by
  have hfactor : 0 < Φ.depth * Φ.maxWidth^2 :=
    Nat.mul_pos Φ.depth_pos (pow_pos Φ.one_le_maxWidth _)
  exact (Nat.le_mul_of_pos_left (Φ.p : ℕ) hfactor).trans
    (Nat.le_mul_of_pos_right _ (Φ.B_pos m))

/-- The frozen source problem encoding is consumed directly, leaving its exact layer records. -/
theorem machineSteps_problemHeader (tail : Program) (oracle : Oracle) (Φ : Network) (m k : ℕ) :
    machineSteps (headerInstructions ++ tail) oracle 4 (initialState (problemEncoding Φ m k)) =
      some (headerOutputState (initialState []) m k Φ.p Φ.f.val Φ.layers.encode) := by
  convert machineSteps_header tail oracle (initialState []) m k Φ.p Φ.f.val Φ.layers.encode using 1
  simp only [headerInputState, initialState, problemEncoding, Network.encode, List.append_assoc]

theorem problemHeader_cost_le (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    headerReadCost m k Φ.p Φ.f.val ≤ 40 * wordLength (Φ.S m) :=
  headerReadCost_le m k Φ.p Φ.f.val (Φ.S m) (Φ.m_le_S m) (hk.trans (Φ.m_le_S m))
    (Φ.p_le_S m) ((Nat.le_of_lt_succ Φ.f.isLt).trans (Φ.p_le_S m))

end Autoformalization.ReLUQuadrature
