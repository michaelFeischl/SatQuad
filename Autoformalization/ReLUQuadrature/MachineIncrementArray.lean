module

public import Autoformalization.ReLUQuadrature.MachineMemoryUpdate
public import Autoformalization.ReLUQuadrature.MachineIncrementBits
public import Autoformalization.ReLUQuadrature.LittleEndianBits

/-! Actual carry execution refines a same-length replacement inside a larger RAM array. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- A real prepared array supplies the bit conditions; its entire updated RAM is recovered exactly. -/
theorem machineSteps_incrementBits_patch (tail : Program) (oracle : Oracle) (frame : MachineState)
    (initial final : List ℕ) (carry base N : ℕ) (hp : 32 ≤ base)
    (hcap : base+initial.length+carry ≤ N)
    (hmem : ∀ i : Fin (initial++(List.replicate carry 1++[0])++final).length,
      frame.memory (base+i.val)=(initial++(List.replicate carry 1++[0])++final)[i.val]) :
    ∃ result,
      machineSteps (incrementBitsPrefix++tail) oracle (5*carry+5)
        (incrementBitsEntry frame (base+initial.length))=some result ∧
      result.pc=8 ∧ result.halted=false ∧ result.memory 5=base+initial.length+carry ∧
      result.input=frame.input ∧ result.answer=frame.answer ∧ result.outputRev=frame.outputRev ∧
      result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      (∀ a, a<5 ∨ 8<a → result.memory a=
        storeWordsMemory frame.memory base (initial++(List.replicate carry 0++[1])++final) a) ∧
      result.elapsed ≤ frame.elapsed+200*(carry+1)*wordLength N := by
  have hstored := storeWordsMemory_eq_self_of_get frame.memory base
    (initial++(List.replicate carry 1++[0])++final) hmem
  have hones : ∀ i, i<carry → frame.memory (base+initial.length+i)=1 := by
    intro i hi
    rw [← congrFun hstored (base+initial.length+i)]
    have h := storeWordsMemory_get_middle frame.memory base initial (List.replicate carry 1++[0]) final
      ⟨i,by simp; omega⟩
    simpa [hi] using h
  have hzero : frame.memory (base+initial.length+carry)=0 := by
    rw [← congrFun hstored (base+initial.length+carry)]
    have h := storeWordsMemory_get_middle frame.memory base initial (List.replicate carry 1++[0]) final
      ⟨carry,by simp⟩
    simpa using h
  obtain ⟨result,hrun,hpc,hh,h5,h6,h7,h8,hi,ha,ho,hq,hist,hm,hout,hcost⟩ :=
    machineSteps_incrementBits_spec tail oracle frame carry (base+initial.length) N (by omega) hcap hones hzero
  refine ⟨result,hrun,hpc,hh,h5,hi,ha,ho,hq,hist,?_,hcost⟩
  intro a hac
  rw [hm a hac]
  have hreplace := storeWordsMemory_replace_middle frame.memory base initial (List.replicate carry 1++[0])
    (List.replicate carry 0++[1]) final (by simp)
  rw [hstored] at hreplace
  exact congrFun hreplace a

/-- The actual RAM replacement agrees with the literal Boolean carry and its arithmetic value. -/
theorem machineSteps_incrementBits_bool_array (tail : Program) (oracle : Oracle) (frame : MachineState)
    (initial final : List Bool) (carry base N : ℕ) (hp : 32 ≤ base)
    (hcap : base+initial.length+carry ≤ N)
    (hmem : ∀ i : Fin (initial++(List.replicate carry true++[false])++final).length,
      frame.memory (base+i.val)=(initial++(List.replicate carry true++[false])++final)[i.val].toNat) :
    ∃ result,
      machineSteps (incrementBitsPrefix++tail) oracle (5*carry+5)
        (incrementBitsEntry frame (base+initial.length))=some result ∧
      result.pc=8 ∧ result.halted=false ∧
      result.input=frame.input ∧ result.answer=frame.answer ∧ result.outputRev=frame.outputRev ∧
      result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      (∀ a, a<5 ∨ 8<a → result.memory a=storeWordsMemory frame.memory base
        ((initial++(List.replicate carry false++[true])++final).map Bool.toNat) a) ∧
      result.elapsed ≤ frame.elapsed+200*(carry+1)*wordLength N ∧
      lowBitsValue (initial++(List.replicate carry false++[true])++final)=
        lowBitsValue (initial++(List.replicate carry true++[false])++final)+2^initial.length := by
  have hm : ∀ i : Fin (initial.map Bool.toNat++(List.replicate carry 1++[0])++final.map Bool.toNat).length,
      frame.memory (base+i.val)=(initial.map Bool.toNat++(List.replicate carry 1++[0])++final.map Bool.toNat)[i.val] := by
    have heq : (initial++(List.replicate carry true++[false])++final).map Bool.toNat=
        initial.map Bool.toNat++(List.replicate carry 1++[0])++final.map Bool.toNat := by simp
    intro i
    have hi : i.val < (initial++(List.replicate carry true++[false])++final).length := by
      have hl := congrArg List.length heq
      simp only [List.length_map] at hl
      omega
    have hmap : i.val < ((initial++(List.replicate carry true++[false])++final).map Bool.toNat).length := by
      simpa only [List.length_map] using hi
    have hg := congrArg (fun xs : List ℕ => xs[i.val]?) heq
    rw [List.getElem?_eq_getElem hmap,List.getElem?_eq_getElem i.isLt] at hg
    have hv := Option.some.inj hg
    simp only [List.getElem_map] at hv
    exact (hmem ⟨i.val,hi⟩).trans hv
  obtain ⟨result,hrun,hpc,hh,h5,hi,ha,ho,hq,hist,hframe,hcost⟩ :=
    machineSteps_incrementBits_patch tail oracle frame (initial.map Bool.toNat) (final.map Bool.toNat)
      carry base N hp (by simpa only [List.length_map] using hcap) hm
  refine ⟨result,?_,hpc,hh,hi,ha,ho,hq,hist,?_,hcost,?_⟩
  · simpa only [List.length_map] using hrun
  · simpa only [List.map_append,List.map_replicate,List.map_cons,List.map_nil,Bool.toNat_false,Bool.toNat_true] using hframe
  · have h := lowBitsValue_increment_suffix initial (List.replicate carry true++false::final)
    rw [incrementLowBits_carry] at h
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

/-- The literal same-length bit array after adding the numerator's binary power. -/
@[expose] def numeratorUpdatedBits (count m : ℕ) : List Bool :=
  (numeratorInitialBits count m).take m++incrementLowBits ((numeratorInitialBits count m).drop m)

theorem numeratorUpdatedBits_value (count m : ℕ) :
    lowBitsValue (numeratorUpdatedBits count m)=2*count+2^m :=
  numeratorInitialBits_increment_value count m

theorem numeratorUpdatedBits_length (count m : ℕ) :
    (numeratorUpdatedBits count m).length=(numeratorInitialBits count m).length :=
  numeratorInitialBits_increment_length count m

/-- A canonical-answer array really undergoes the numerator carry, with every bit and frame field retained. -/
theorem machineSteps_numeratorCarry (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count m base N : ℕ) (hp : 32 ≤ base)
    (hcap : base+(numeratorInitialBits count m).length ≤ N)
    (hmem : ∀ i : Fin (numeratorInitialBits count m).length,
      frame.memory (base+i.val)=(numeratorInitialBits count m)[i.val].toNat) :
    ∃ steps result,
      steps ≤ 5*(numeratorInitialBits count m).length+5 ∧
      machineSteps (incrementBitsPrefix++tail) oracle steps (incrementBitsEntry frame (base+m))=some result ∧
      result.pc=8 ∧ result.halted=false ∧ result.input=frame.input ∧ result.answer=frame.answer ∧
      result.outputRev=frame.outputRev ∧ result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      (∀ a, a<5 ∨ 8<a → result.memory a=
        storeWordsMemory frame.memory base ((numeratorUpdatedBits count m).map Bool.toNat) a) ∧
      result.elapsed ≤ frame.elapsed+200*((numeratorInitialBits count m).length+1)*wordLength N := by
  obtain ⟨carry,rest,hcarry⟩ := numeratorInitialBits_carry count m
  have hm : m ≤ (numeratorInitialBits count m).length := by rw [numeratorInitialBits_length]; omega
  have hlen : ((numeratorInitialBits count m).take m).length=m := by simp [List.length_take,Nat.min_eq_left hm]
  have hfull : numeratorInitialBits count m=
      (numeratorInitialBits count m).take m++(List.replicate carry true++[false])++rest := by
    conv_lhs => rw [← List.take_append_drop m (numeratorInitialBits count m)]
    rw [hcarry]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have htotal := congrArg List.length hfull
  simp only [List.length_append,List.length_replicate,List.length_singleton,hlen] at htotal
  have hafter : numeratorUpdatedBits count m=
      (numeratorInitialBits count m).take m++(List.replicate carry false++[true])++rest := by
    rw [numeratorUpdatedBits,hcarry,incrementLowBits_carry]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hbefore : ∀ i : Fin ((numeratorInitialBits count m).take m++
      (List.replicate carry true++[false])++rest).length,
      frame.memory (base+i.val)=((numeratorInitialBits count m).take m++
        (List.replicate carry true++[false])++rest)[i.val].toNat := by
    intro i
    have hi : i.val < (numeratorInitialBits count m).length := by
      have hl := congrArg List.length hfull
      omega
    have hg := congrArg (fun xs : List Bool => xs[i.val]?) hfull
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt] at hg
    exact (hmem ⟨i.val,hi⟩).trans (congrArg Bool.toNat (Option.some.inj hg))
  obtain ⟨result,hrun,hpc,hh,hi,ha,ho,hq,hist,hframe,hcost,hvalue⟩ :=
    machineSteps_incrementBits_bool_array tail oracle frame ((numeratorInitialBits count m).take m) rest
      carry base N hp (by rw [hlen]; omega) hbefore
  refine ⟨5*carry+5,result,by omega,?_,hpc,hh,hi,ha,ho,hq,hist,?_,?_⟩
  · simpa only [hlen] using hrun
  · rw [hafter]
    exact hframe
  · have hc : carry+1 ≤ (numeratorInitialBits count m).length+1 := by omega
    exact hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (wordLength N)
      (Nat.mul_le_mul_left 200 hc)) frame.elapsed)

end Autoformalization.ReLUQuadrature
