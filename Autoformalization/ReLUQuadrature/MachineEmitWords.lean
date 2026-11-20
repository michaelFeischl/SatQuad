module

public import Autoformalization.ReLUQuadrature.MachineEmitWordsSteps

/-! Actual canonical list encoding from consecutive RAM words. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_emitWords_loop (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer : ℕ) (xs : List ℕ) (carry elapsed cap : ℕ) (bytes : List Bool)
    (hp : 32≤pointer) (hend : pointer+xs.length≤cap)
    (hmem : ∀ i : Fin xs.length, frame.memory (pointer+i.val)=xs[i.val])
    (hvalues : ∀ x∈xs, x≤cap) :
    ∃ finalElapsed finalCarry,
      machineSteps (emitWordsPrefix++tail) oracle (6*xs.length+1)
        (emitWordsState frame 2 pointer xs.length carry elapsed bytes)=
        some (emitWordsState frame 8 (pointer+xs.length) 0 finalCarry finalElapsed
          (bytes++xs.flatMap encodeNat)) ∧
      finalElapsed≤elapsed+(91*xs.length+14)*wordLength cap := by
  induction xs generalizing pointer carry elapsed bytes with
  | nil =>
    refine ⟨elapsed+14,carry,?_,?_⟩
    · simpa only [List.length_nil,List.flatMap_nil,List.append_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
        machineSteps_emitWords_zero tail oracle frame pointer carry elapsed bytes
    · have hw := wordLength_pos cap
      simp only [List.length_nil,Nat.mul_zero,Nat.zero_add]
      omega
  | cons x xs ih =>
    have hhead : frame.memory pointer=x := by simpa using hmem ⟨0,by simp⟩
    have htail : ∀ i : Fin xs.length, frame.memory (pointer+1+i.val)=xs[i.val] := by
      intro i
      have h := hmem ⟨i.val+1,by simp⟩
      simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    let next := elapsed+emitWordsIterationCost pointer (x::xs).length x
    obtain ⟨e,last,hr,hcost⟩ := ih (pointer+1) x next (bytes++encodeNat x)
      (by omega) (by simp only [List.length_cons] at hend; omega) htail
      (fun y hy => hvalues y (List.mem_cons_of_mem x hy))
    have hstep := machineSteps_emitWords_iteration tail oracle frame pointer (x::xs).length carry elapsed bytes
      hp (by simp)
    rw [hhead] at hstep
    refine ⟨e,last,?_,?_⟩
    · rw [show 6*(x::xs).length+1=6+(6*xs.length+1) by simp only [List.length_cons]; omega,
        machineSteps_add,hstep,Option.bind_some]
      simpa only [List.length_cons,Nat.add_sub_cancel,List.flatMap_cons,List.append_assoc,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,next] using hr
    · have hc := emitWordsIterationCost_le pointer (x::xs).length x cap (by omega)
        (by omega) (hvalues x List.mem_cons_self)
      dsimp only [next] at hcost
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc] at hc hcost ⊢
      omega

/-- The actual initial control observations are sufficient; header emission and one initialization execute. -/
theorem machineSteps_emitWords (tail : Program) (oracle : Oracle) (s : MachineState)
    (pointer cap : ℕ) (xs : List ℕ) (hpc : s.pc=0) (hh : s.halted=false)
    (hcount : s.memory 4=xs.length) (hptr : s.memory 5=pointer)
    (hp : 32≤pointer) (hend : pointer+xs.length≤cap)
    (hmem : ∀ i : Fin xs.length, s.memory (pointer+i.val)=xs[i.val])
    (hvalues : ∀ x∈xs, x≤cap) :
    ∃ result,
      machineSteps (emitWordsPrefix++tail) oracle (6*xs.length+3) s=some result ∧
      result.pc=8 ∧ result.halted=false ∧ result.outputBits=s.outputBits++encodeList encodeNat xs ∧
      result.memory 4=0 ∧ result.memory 5=pointer+xs.length ∧
      (∀ a, a<4 ∨ 7<a → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.queryRev=s.queryRev ∧
      result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+100*(xs.length+1)*wordLength cap := by
  let init := emitWordsInitResult s
  have hentry : emitWordsState s 2 pointer xs.length (s.memory 6) init.elapsed (encodeNat xs.length)=init := by
    simp only [emitWordsState,init,emitWordsInitResult,MachineState.write,hcount]
    congr 1
    · funext a
      by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
        by_cases h7 : a=7 <;> simp_all
    · exact hh.symm
  obtain ⟨elapsed,last,hr,hcost⟩ := machineSteps_emitWords_loop tail oracle s pointer xs (s.memory 6)
    init.elapsed cap (encodeNat xs.length) hp hend hmem hvalues
  rw [hentry] at hr
  let result := emitWordsState s 8 (pointer+xs.length) 0 last elapsed (encodeList encodeNat xs)
  refine ⟨result,?_,rfl,rfl,?_,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_⟩
  · rw [show 6*xs.length+3=2+(6*xs.length+1) by omega,machineSteps_add,
      machineSteps_emitWords_init tail oracle s hpc hh,Option.bind_some]
    exact hr
  · simp [result,emitWordsState,MachineState.outputBits,List.reverse_append]
  · intro a ha
    simp [result,emitWordsState,show a≠4 by omega,show a≠5 by omega,show a≠6 by omega,show a≠7 by omega]
  · have hv : xs.length≤cap := by omega
    have hb := bits_length_le_wordLength_of_le hv
    have hw := wordLength_mono hv
    have hW := wordLength_pos cap
    change elapsed≤_
    change elapsed≤s.elapsed+16+2*(s.memory 4).bits.length+wordLength (s.memory 4)+
      (91*xs.length+14)*wordLength cap at hcost
    rw [hcount] at hcost
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at hcost ⊢
    omega

end Autoformalization.ReLUQuadrature
