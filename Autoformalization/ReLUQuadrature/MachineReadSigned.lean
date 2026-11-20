module

public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.Semantics.Coefficient

import Mathlib.Data.Nat.Size

/-! Literal sign/magnitude input parsing for the frozen signed parameter encoding. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Scratch cells 6 and 7 receive the sign bit and unsigned magnitude. -/
def readSignedInstructions : Program := [.readInput 6 2, .readNatInput 7]

def readSignedCost (z : ℤ) : ℕ :=
  17 + 2 * z.natAbs.bits.length + wordLength z.natAbs

def readSignedInput (frame : MachineState) (z : ℤ) (suffix : List Bool) : MachineState :=
  { frame with pc := 0, input := encodeInt z ++ suffix, halted := false }

def readSignedOutput (frame : MachineState) (z : ℤ) (suffix : List Bool) : MachineState :=
  { frame with
    pc := 2
    memory := fun a => if a = 7 then z.natAbs else if a = 6 then (if z < 0 then 1 else 0)
      else frame.memory a
    input := suffix
    elapsed := frame.elapsed + readSignedCost z
    halted := false }

/-- The actual source sign bit and canonical magnitude word are parsed without changing the frame. -/
theorem machineSteps_readSigned (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z : ℤ) (suffix : List Bool) :
    machineSteps (readSignedInstructions ++ tail) oracle 2 (readSignedInput frame z suffix) =
      some (readSignedOutput frame z suffix) := by
  simp [machineSteps, machineStep, readSignedInstructions, readSignedInput, readSignedOutput,
    encodeInt, MachineState.write, instructionCost, Instruction.immediates, machineReadCost,
    readSignedCost, wordLength]
  omega

/-- Source coefficient bounds give linear bit-reading cost, including the endpoint magnitude 2^p. -/
theorem readSignedCost_coefficient_le {p : ℕ+} (a : Coefficient p) :
    readSignedCost a.val ≤ 24 * (p : ℕ) := by
  have ha : a.val.natAbs ≤ 2 ^ (p : ℕ) := by
    have h : (a.val.natAbs : ℤ) ≤ (2 : ℤ)^(p : ℕ) := by
      simpa only [Int.natCast_natAbs] using a.property
    exact_mod_cast h
  have hb : a.val.natAbs.bits.length ≤ (p : ℕ)+1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size ha).trans_eq Nat.size_pow
  have hw := wordLength_le_bits_length_add_one a.val.natAbs
  have hp := p.pos
  unfold readSignedCost
  omega

end Autoformalization.ReLUQuadrature
