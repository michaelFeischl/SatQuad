module

public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.BinaryEncoding

/-! Actual streaming emission of a length-prefixed RAM bit array, without large-word reconstruction. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def emitBitsPrefix : Program :=
  [.literal 7 1,.literal 8 0,.copy 9 4,.branchZero 9 7,.writeOutput 7,.sub 9 9 7,.jump 3,
   .writeOutput 8,.copy 9 4,.branchZero 9 15,.load 6 5,.writeOutput 6,.add 5 5 7,.sub 9 9 7,.jump 9]

def emitBitsState (frame : MachineState) (pc total pointer remaining bit elapsed : ℕ)
    (bytes : List Bool) : MachineState :=
  {frame with
    pc:=pc
    memory:=fun a=>if a=4 then total else if a=5 then pointer else if a=6 then bit else
      if a=7 then 1 else if a=8 then 0 else if a=9 then remaining else frame.memory a
    outputRev:=bytes.reverse++frame.outputRev
    elapsed:=elapsed
    halted:=false}

/-- Explicit prepared controls, not an executed memory loader. -/
def emitBitsEntry (frame : MachineState) (count base : ℕ) : MachineState :=
  {(frame.write 4 count).write 5 base with pc:=0,halted:=false}

theorem emitBitsEntry_eq_self (frame : MachineState) (hpc : frame.pc=0) (hh : frame.halted=false) :
    emitBitsEntry frame (frame.memory 4) (frame.memory 5)=frame := by
  rcases frame with ⟨pc,mem,input,answer,output,query,history,time,halted⟩
  change pc=0 at hpc
  change halted=false at hh
  subst pc
  subst halted
  simp only [emitBitsEntry,MachineState.write,MachineState.mk.injEq,true_and,and_true]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> simp_all

theorem machineSteps_emitBits_init (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count base : ℕ) :
    machineSteps (emitBitsPrefix++tail) oracle 3 (emitBitsEntry frame count base)=
      some (emitBitsState frame 3 count base count (frame.memory 6)
        (frame.elapsed+31+wordLength count) []) := by
  simp [machineSteps,machineStep,emitBitsPrefix,emitBitsEntry,emitBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all
  · omega

theorem machineSteps_emitBits_unary_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer remaining bit elapsed : ℕ) (bytes : List Bool) :
    machineSteps (emitBitsPrefix++tail) oracle 4
      (emitBitsState frame 3 total pointer (remaining+1) bit elapsed bytes)=
      some (emitBitsState frame 3 total pointer remaining bit
        (elapsed+56+2*wordLength (remaining+1)) (bytes++[true])) := by
  simp [machineSteps,machineStep,emitBitsPrefix,emitBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,List.reverse_append]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all
  · omega

/-- Emit the actual false delimiter and reset the remaining counter from the total length. -/
theorem machineSteps_emitBits_transition (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer bit elapsed : ℕ) (bytes : List Bool) :
    machineSteps (emitBitsPrefix++tail) oracle 3
      (emitBitsState frame 3 total pointer 0 bit elapsed bytes)=
      some (emitBitsState frame 9 total pointer total bit
        (elapsed+46+wordLength total) (bytes++[false])) := by
  simp [machineSteps,machineStep,emitBitsPrefix,emitBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,List.reverse_append]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all
  · omega

theorem machineSteps_emitBits_unary (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining total pointer bit elapsed N : ℕ) (hcap : remaining≤N) (bytes : List Bool) :
    ∃ finalElapsed,
      machineSteps (emitBitsPrefix++tail) oracle (4*remaining+3)
        (emitBitsState frame 3 total pointer remaining bit elapsed bytes)=
        some (emitBitsState frame 9 total pointer total bit finalElapsed
          (bytes++List.replicate remaining true++[false])) ∧
      finalElapsed≤elapsed+(56+2*wordLength N)*remaining+46+wordLength total := by
  induction remaining generalizing elapsed bytes with
  | zero =>
    refine ⟨elapsed+46+wordLength total,?_,by simp⟩
    simpa using machineSteps_emitBits_transition tail oracle frame total pointer bit elapsed bytes
  | succ remaining ih =>
    obtain ⟨e,he,hcost⟩ := ih (elapsed+56+2*wordLength (remaining+1)) (by omega) (bytes++[true])
    refine ⟨e,?_,?_⟩
    · rw [show 4*(remaining+1)+3=4+(4*remaining+3) by omega,machineSteps_add,
        machineSteps_emitBits_unary_one,Option.bind_some]
      simpa [List.replicate_succ,List.append_assoc] using he
    · have hw := wordLength_mono hcap
      nlinarith only [hcost,hw]

/-- The actual loop test, indirect read and output-bit write. -/
theorem machineSteps_emitBits_payload_write (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer remaining oldBit elapsed : ℕ) (bit : Bool) (hp : 32≤pointer)
    (hmem : frame.memory pointer=bit.toNat) (bytes : List Bool) :
    machineSteps (emitBitsPrefix++tail) oracle 3
      (emitBitsState frame 9 total pointer (remaining+1) oldBit elapsed bytes)=
      some (emitBitsState frame 12 total pointer (remaining+1) bit.toNat
        (elapsed+48+wordLength (remaining+1)+wordLength pointer) (bytes++[bit])) := by
  have h4 : pointer ≠ 4 := by omega
  have h5 : pointer ≠ 5 := by omega
  have h6 : pointer ≠ 6 := by omega
  have h7 : pointer ≠ 7 := by omega
  have h8 : pointer ≠ 8 := by omega
  have h9 : pointer ≠ 9 := by omega
  cases bit <;>
    simp [machineSteps,machineStep,emitBitsPrefix,emitBitsState,MachineState.write,
      instructionCost,Instruction.immediates,wordLength,h4,h5,h6,h7,h8,h9,hmem,
      List.reverse_append]
  all_goals constructor
  all_goals first
    | (funext a
       by_cases ha4 : a=4 <;> by_cases ha5 : a=5 <;> by_cases ha6 : a=6 <;>
         by_cases ha7 : a=7 <;> by_cases ha8 : a=8 <;> by_cases ha9 : a=9 <;> simp_all)
    | omega

theorem machineSteps_emitBits_payload_advance (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer remaining bit elapsed : ℕ) (bytes : List Bool) :
    machineSteps (emitBitsPrefix++tail) oracle 3
      (emitBitsState frame 12 total pointer (remaining+1) bit elapsed bytes)=
      some (emitBitsState frame 9 total (pointer+1) remaining bit
        (elapsed+56+wordLength (remaining+1)+wordLength pointer) bytes) := by
  simp [machineSteps,machineStep,emitBitsPrefix,emitBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases ha4 : a=4 <;> by_cases ha5 : a=5 <;> by_cases ha6 : a=6 <;>
      by_cases ha7 : a=7 <;> by_cases ha8 : a=8 <;> by_cases ha9 : a=9 <;> simp_all
  · omega

theorem machineSteps_emitBits_payload_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer remaining oldBit elapsed : ℕ) (bit : Bool) (hp : 32≤pointer)
    (hmem : frame.memory pointer=bit.toNat) (bytes : List Bool) :
    machineSteps (emitBitsPrefix++tail) oracle 6
      (emitBitsState frame 9 total pointer (remaining+1) oldBit elapsed bytes)=
      some (emitBitsState frame 9 total (pointer+1) remaining bit.toNat
        (elapsed+104+2*wordLength (remaining+1)+2*wordLength pointer) (bytes++[bit])) := by
  rw [show 6=3+3 from rfl,machineSteps_add,machineSteps_emitBits_payload_write _ _ _ _ _ _ _ _ bit hp hmem,
    Option.bind_some,machineSteps_emitBits_payload_advance]
  congr 2
  omega

theorem machineSteps_emitBits_payload_zero (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer bit elapsed : ℕ) (bytes : List Bool) :
    machineSteps (emitBitsPrefix++tail) oracle 1 (emitBitsState frame 9 total pointer 0 bit elapsed bytes)=
      some (emitBitsState frame 15 total pointer 0 bit (elapsed+19) bytes) := by
  simp [machineSteps,machineStep,emitBitsPrefix,emitBitsState,instructionCost,Instruction.immediates,wordLength]

/-- Read each real Boolean RAM cell, preserving its order and leaving the heap unchanged. -/
theorem machineSteps_emitBits_payload (tail : Program) (oracle : Oracle) (frame : MachineState)
    (bits : List Bool) (total pointer oldBit elapsed N : ℕ) (hp : 32≤pointer)
    (hcap : pointer+bits.length≤N)
    (hmem : ∀ i : Fin bits.length, frame.memory (pointer+i.val)=bits[i.val].toNat) (bytes : List Bool) :
    ∃ finalElapsed lastBit,
      machineSteps (emitBitsPrefix++tail) oracle (6*bits.length+1)
        (emitBitsState frame 9 total pointer bits.length oldBit elapsed bytes)=
        some (emitBitsState frame 15 total (pointer+bits.length) 0 lastBit finalElapsed (bytes++bits)) ∧
      finalElapsed≤elapsed+(104+4*wordLength N)*bits.length+19 := by
  induction bits generalizing pointer oldBit elapsed bytes with
  | nil =>
    refine ⟨elapsed+19,oldBit,?_,by simp⟩
    simpa using machineSteps_emitBits_payload_zero tail oracle frame total pointer oldBit elapsed bytes
  | cons bit bits ih =>
    have hfirst : frame.memory pointer=bit.toNat := by simpa using hmem ⟨0,by simp⟩
    have htail : ∀ i : Fin bits.length, frame.memory (pointer+1+i.val)=bits[i.val].toNat := by
      intro i
      have h := hmem i.succ
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    let nextElapsed := elapsed+104+2*wordLength (bits.length+1)+2*wordLength pointer
    obtain ⟨e,lastBit,he,hcost⟩ := ih (pointer+1) bit.toNat nextElapsed (by omega)
      (by simp only [List.length_cons] at hcap; omega) htail (bytes++[bit])
    refine ⟨e,lastBit,?_,?_⟩
    · rw [List.length_cons,show 6*(bits.length+1)+1=6+(6*bits.length+1) by omega,machineSteps_add,
        machineSteps_emitBits_payload_one _ _ _ _ _ _ _ _ bit hp hfirst,Option.bind_some]
      simpa [nextElapsed,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he
    · have hl := wordLength_mono (show bits.length+1≤N by simp only [List.length_cons] at hcap; omega)
      have hpw := wordLength_mono (show pointer≤N by simp only [List.length_cons] at hcap; omega)
      dsimp only [nextElapsed] at hcost
      simp only [List.length_cons]
      nlinarith only [hcost,hl,hpw]

/-- Full actual emission of unary length, false delimiter and the stored payload. -/
theorem machineSteps_emitBits (tail : Program) (oracle : Oracle) (frame : MachineState)
    (bits : List Bool) (base N : ℕ) (hp : 32≤base) (hcap : base+bits.length≤N)
    (hmem : ∀ i : Fin bits.length, frame.memory (base+i.val)=bits[i.val].toNat) :
    ∃ elapsed lastBit,
      machineSteps (emitBitsPrefix++tail) oracle (10*bits.length+7) (emitBitsEntry frame bits.length base)=
        some (emitBitsState frame 15 bits.length (base+bits.length) 0 lastBit elapsed
          (List.replicate bits.length true++false::bits)) ∧
      elapsed≤frame.elapsed+300*(bits.length+1)*wordLength N := by
  obtain ⟨eUnary,hUnary,cUnary⟩ := machineSteps_emitBits_unary tail oracle frame bits.length bits.length base
    (frame.memory 6) (frame.elapsed+31+wordLength bits.length) N (by omega) []
  obtain ⟨e,lastBit,hPayload,cPayload⟩ := machineSteps_emitBits_payload tail oracle frame bits bits.length
    base (frame.memory 6) eUnary N hp hcap hmem (List.replicate bits.length true++[false])
  refine ⟨e,lastBit,?_,?_⟩
  · rw [show 10*bits.length+7=3+((4*bits.length+3)+(6*bits.length+1)) by omega,
      machineSteps_add,machineSteps_emitBits_init,Option.bind_some,machineSteps_add,hUnary,Option.bind_some]
    simpa [List.append_assoc] using hPayload
  · have hw := wordLength_mono (show bits.length≤N by omega)
    have hpos : 0<wordLength N := by unfold wordLength; omega
    nlinarith only [cUnary,cPayload,hw,hpos]

/-- The complete frame for actual output emission; the original RAM is read-only. -/
theorem machineSteps_emitBits_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (bits : List Bool) (base N : ℕ) (hp : 32≤base) (hcap : base+bits.length≤N)
    (hmem : ∀ i : Fin bits.length, frame.memory (base+i.val)=bits[i.val].toNat) :
    ∃ result,
      machineSteps (emitBitsPrefix++tail) oracle (10*bits.length+7) (emitBitsEntry frame bits.length base)=some result ∧
      result.pc=15 ∧ result.halted=false ∧ result.memory 4=bits.length ∧ result.memory 5=base+bits.length ∧
      result.memory 7=1 ∧ result.memory 8=0 ∧ result.memory 9=0 ∧
      result.outputBits=frame.outputBits++(List.replicate bits.length true++false::bits) ∧
      result.input=frame.input ∧ result.answer=frame.answer ∧ result.queryRev=frame.queryRev ∧
      result.queriesRev=frame.queriesRev ∧ (∀ a, a<4 ∨ 9<a → result.memory a=frame.memory a) ∧
      result.elapsed≤frame.elapsed+300*(bits.length+1)*wordLength N := by
  obtain ⟨e,lastBit,hrun,hcost⟩ := machineSteps_emitBits tail oracle frame bits base N hp hcap hmem
  refine ⟨_,hrun,?_⟩
  simp [emitBitsState,MachineState.outputBits]
  constructor
  · intro a ha
    simp [show a ≠ 4 by omega,show a ≠ 5 by omega,show a ≠ 6 by omega,
      show a ≠ 7 by omega,show a ≠ 8 by omega,show a ≠ 9 by omega]
  · exact hcost

/-- Canonical payload cells produce the exact frozen encodeNat, including value zero. -/
theorem machineSteps_emitNatBits (tail : Program) (oracle : Oracle) (frame : MachineState)
    (value base N : ℕ) (hp : 32≤base) (hcap : base+value.bits.length≤N)
    (hmem : ∀ i : Fin value.bits.length, frame.memory (base+i.val)=value.bits[i.val].toNat) :
    ∃ result,
      machineSteps (emitBitsPrefix++tail) oracle (10*value.bits.length+7)
        (emitBitsEntry frame value.bits.length base)=some result ∧
      result.pc=15 ∧ result.halted=false ∧ result.outputBits=frame.outputBits++encodeNat value ∧
      result.elapsed≤frame.elapsed+300*(value.bits.length+1)*wordLength N := by
  obtain ⟨r,hr,hpc,hh,_,_,_,_,_,ho,_,_,_,_,_,hc⟩ :=
    machineSteps_emitBits_spec tail oracle frame value.bits base N hp hcap hmem
  refine ⟨r,hr,hpc,hh,?_,hc⟩
  simpa only [encodeNat,List.append_assoc,List.cons_append,List.nil_append] using ho

end Autoformalization.ReLUQuadrature
