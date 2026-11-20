module

public import Autoformalization.ReLUQuadrature.MachineConstantMultiplierIteration

/-! Whole-list execution of the actual unsigned multiplier loop, with literal source records. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Iterate the actual MSB array while retaining the exact existing source circuit fold. -/
theorem machineSteps_constantMultiplier_loop (tail : Program) (o : Oracle) {m n B : ℕ}
    (base : GateChain m n) (wiring : Fin B → Fin n) (bits : List Bool) (c : BooleanCircuit B B)
    (s : MachineState) (L T O A G cap : ℕ)
    (hp : s.pc=20) (hh : s.halted=false)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hOmem : s.memory 31=O) (hcount : s.memory 13=bits.length) (hptr : s.memory 15=A)
    (hvmem : s.memory 8=n+c.gateCount) (hGmem : s.memory 12=G)
    (hL : 32 ≤ L) (hT : 32 ≤ T) (hO : 32 ≤ O) (hA : 32 ≤ A)
    (hLG : L+B ≤ G) (hTG : T+B ≤ G) (hOG : O+B ≤ G) (hAG : A+bits.length ≤ G)
    (hLT : L+B ≤ T ∨ T+B ≤ L) (hOL : O+B ≤ L ∨ L+B ≤ O)
    (hOT : O+B ≤ T ∨ T+B ≤ O)
    (hAT : A+bits.length ≤ T ∨ T+B ≤ A) (hAO : A+bits.length ≤ O ∨ O+B ≤ A)
    (hGC : G+3*multiplierRemainingGates B bits ≤ cap)
    (hvC : n+c.gateCount+multiplierRemainingGates B bits ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val)
    (hprevious : ∀ i : Fin B, s.memory (T+i.val)=((base.splice c.chain wiring).2 (c.outputs i)).val)
    (hbits : ∀ i : Fin bits.length, s.memory (A+i.val)=bits[i.val].toNat) :
    ∃ result, machineSteps (constantMultiplierMachinePrefix++tail) o (constantMultiplierLoopFuel B bits) s=some result ∧
      ConstantMultiplierLoopPost s result base c wiring bits L T O A G ∧
      result.elapsed ≤ s.elapsed+50000*(B+1)*(bits.length+1)*wordLength cap := by
  induction bits generalizing c s T O A G with
  | nil =>
    let result := {s with pc:=253,elapsed:=s.elapsed+25}
    let pre := constantMultiplierInitInstructions++relocateProgram 7 appendGatePrefix++relocateProgram 14 fillPrefix
    have hpre : pre.length=20 := by decide
    have hr := machineSteps_constantMultiplier_exit pre (relocateProgram 22 multiplierMachinePrefix++
      constantMultiplierFooterInstructions++tail) hpre o s hp hh hcount
    refine ⟨result,?_,?_,?_⟩
    · simpa only [constantMultiplierLoopFuel_nil,pre,constantMultiplierMachinePrefix,List.append_assoc] using hr
    · refine ⟨rfl,hh,hcount,?_,?_,?_,hTmem,hOmem,?_,hprevious,hinputs,?_,
        fun _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩
      · simpa using hptr
      · simpa [multiplierRemainingGates] using hvmem
      · simpa [multiplierRemainingGates] using hGmem
      · intro i hi
        simp [multiplierRemainingGates] at hi
      · exact fun i => Fin.elim0 i
    · have hK := wordLength_pos cap
      change s.elapsed+25 ≤ _
      simp only [List.length_nil]
      nlinarith only [hK,Nat.zero_le (B*wordLength cap)]
  | cons bit bits ih =>
    let nextC := BooleanCircuit.multiplierStep bit c
    let nextT := if bit then O else T
    let nextO := if bit then T else O
    let nextG := G+3+(if bit then 48*B else 0)
    have hlen : (bit::bits).length=bits.length+1 := rfl
    have hremaining := multiplierRemainingGates_cons B bit bits
    have hgates : 3*multiplierRemainingGates B (bit::bits)=
        3+(if bit then 48*B else 0)+3*multiplierRemainingGates B bits := by
      rw [hremaining]
      cases bit <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
    have hvalue (i : Fin B) : (wiring i).val ≤ cap := by have hi := (wiring i).isLt; omega
    have hprevC (i : Fin B) : ((base.splice c.chain wiring).2 (c.outputs i)).val ≤ cap := by
      have hi := ((base.splice c.chain wiring).2 (c.outputs i)).isLt
      change ((base.splice c.chain wiring).2 (c.outputs i)).val < n+c.gateCount at hi
      omega
    have hbit : s.memory (s.memory 15)=bit.toNat := by
      rw [hptr]
      simpa using hbits ⟨0,by simp⟩
    obtain ⟨r,hrun,post,rcost⟩ := machineSteps_constantMultiplier_iteration tail o s bit B L T O G
      (n+c.gateCount) cap (fun i => (wiring i).val)
      (fun i => ((base.splice c.chain wiring).2 (c.outputs i)).val) hp hh
      (by rw [hcount]; simp) (by rw [hcount]; omega) (by omega)
      hLmem hBmem hTmem hOmem hbit hvmem hGmem hL hT hO hLG hTG hOG hLT hOL hOT
      (by omega) (by rw [hremaining] at hvC; omega) hinputs hprevious hvalue hprevC
    have hnextCount : r.memory 13=bits.length := by rw [post.remaining_eq,hcount]; simp
    have hnextPtr : r.memory 15=A+1 := by rw [post.bits_pointer_eq,hptr]
    have hnextWire : r.memory 8=n+nextC.gateCount := by
      rw [post.wire_eq]
      simp only [nextC,BooleanCircuit.multiplierStep_gateCount]
      omega
    have hnextG : r.memory 12=nextG := post.pointer_eq
    have hnextPrev (i : Fin B) : r.memory (nextT+i.val)=
        ((base.splice nextC.chain wiring).2 (nextC.outputs i)).val := by
      rw [post.outputs_eq,GateChain.splice_multiplierStep_output]
    have hnextBits (i : Fin bits.length) : r.memory (A+1+i.val)=bits[i.val].toNat := by
      rw [post.memory_eq _ (not_mem_constantMultiplierScratch _ (by omega))
        (Or.inl (by omega)) (by omega) (by omega)]
      simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hbits i.succ
    have hnextGC : nextG+3*multiplierRemainingGates B bits ≤ cap := by dsimp only [nextG]; omega
    have hnextVC : n+nextC.gateCount+multiplierRemainingGates B bits ≤ cap := by
      simp only [nextC,BooleanCircuit.multiplierStep_gateCount]
      rw [hremaining] at hvC
      omega
    obtain ⟨result,hfinal,final,finalCost⟩ := ih (c:=nextC) (s:=r) (T:=nextT) (O:=nextO) (A:=A+1) (G:=nextG)
      post.pc_eq post.halted_eq
      ((post.metadata_eq 19 (by simp)).trans hLmem) ((post.metadata_eq 20 (by simp)).trans hBmem)
      post.current_pointer_eq post.spare_pointer_eq hnextCount hnextPtr hnextWire hnextG
      (by dsimp only [nextT]; split <;> assumption) (by dsimp only [nextO]; split <;> assumption) (by omega)
      (by dsimp only [nextG]; omega)
      (by dsimp only [nextT,nextG]; split <;> omega) (by dsimp only [nextO,nextG]; split <;> omega)
      (by dsimp only [nextG]; omega)
      (by dsimp only [nextT]; split <;> omega) (by dsimp only [nextO]; split <;> omega)
      (by dsimp only [nextT,nextO]; cases bit <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega)
      (by dsimp only [nextT]; split <;> omega) (by dsimp only [nextO]; split <;> omega)
      hnextGC hnextVC post.input_table_eq hnextPrev hnextBits
    have fm (i : ℕ) (hi : i∉constantMultiplierScratch)
        (hrec : i<G ∨ G+3*multiplierRemainingGates B (bit::bits) ≤ i)
        (htab : i<T ∨ T+B ≤ i) (hout : i<O ∨ O+B ≤ i) : result.memory i=s.memory i := by
      rw [final.memory_eq i hi (by dsimp only [nextG]; omega)
        (by dsimp only [nextT]; split <;> assumption) (by dsimp only [nextO]; split <;> assumption)]
      exact post.memory_eq i hi (by omega) htab hout
    have headRecords (i : ℕ) (hi : i<3+(if bit then 48*B else 0)) :
        (base.splice nextC.chain wiring).1.ramWords[(base.splice c.chain wiring).1.ramWords.length+i]? =
          some (r.memory (G+i)) := by
      rw [GateChain.splice_multiplierStep_ramWords,List.append_assoc]
      change ((base.splice c.chain wiring).1.ramWords++multiplierRecordWords bit B (n+c.gateCount)
        (fun j => (wiring j).val) (fun j => ((base.splice c.chain wiring).2 (c.outputs j)).val))[
          (base.splice c.chain wiring).1.ramWords.length+i]? = _
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      have hb : i<(multiplierRecordWords bit B (n+c.gateCount) (fun j => (wiring j).val)
          (fun j => ((base.splice c.chain wiring).2 (c.outputs j)).val)).length := by
        simpa only [multiplierRecordWords_length] using hi
      rw [List.getElem?_eq_getElem hb,post.records_eq i hb]
    refine ⟨result,?_,?_,?_⟩
    · rw [constantMultiplierLoopFuel_cons,machineSteps_add,hrun,Option.bind_some]
      exact hfinal
    · refine ⟨final.pc_eq,final.halted_eq,final.remaining_eq,?_,?_,?_,
        final.current_pointer_eq,final.spare_pointer_eq,?_,final.outputs_eq,final.input_table_eq,?_,
        ?_,?_,final.input_eq.trans post.input_eq,final.answer_eq.trans post.answer_eq,
        final.output_eq.trans post.output_eq,final.query_eq.trans post.query_eq,
        final.history_eq.trans post.history_eq,fm⟩
      · rw [final.bits_pointer_eq]
        simp only [List.length_cons]
        omega
      · rw [final.wire_eq,hremaining]
        simp only [nextC,BooleanCircuit.multiplierStep_gateCount]
        omega
      · rw [final.pointer_eq]
        dsimp only [nextG]
        omega
      · intro i hi
        simp only [List.foldl_cons]
        by_cases hhead : i<3+(if bit then 48*B else 0)
        · rw [base.splice_multiplier_foldl_prefix_get nextC wiring bits
            ((base.splice c.chain wiring).1.ramWords.length+i)
            (by rw [GateChain.splice_multiplierStep_ramWords_length]; omega),headRecords i hhead]
          congr 1
          symm
          exact final.memory_eq _ (not_mem_constantMultiplierScratch _ (by omega))
            (Or.inl (by dsimp only [nextG]; omega))
            (Or.inr (by dsimp only [nextT]; split <;> omega))
            (Or.inr (by dsimp only [nextO]; split <;> omega))
        · have hj : i-(3+(if bit then 48*B else 0))<3*multiplierRemainingGates B bits := by omega
          have he := final.records_eq _ hj
          have hlength := base.splice_multiplierStep_ramWords_length c wiring bit
          change (base.splice nextC.chain wiring).1.ramWords.length=
            (base.splice c.chain wiring).1.ramWords.length+3+(if bit then 48*B else 0) at hlength
          rw [hlength] at he
          have hindex : (base.splice c.chain wiring).1.ramWords.length+3+(if bit then 48*B else 0)+
              (i-(3+(if bit then 48*B else 0)))=(base.splice c.chain wiring).1.ramWords.length+i := by omega
          have haddr : nextG+(i-(3+(if bit then 48*B else 0)))=G+i := by dsimp only [nextG]; omega
          rw [hindex,haddr] at he
          exact he
      · intro i
        rw [fm _ (not_mem_constantMultiplierScratch _ (by omega)) (Or.inl (by omega)) (by omega) (by omega)]
        exact hbits i
      · intro i
        exact (final.headers_eq i).trans (post.headers_eq i)
      · intro i hi
        exact (final.metadata_eq i hi).trans (post.metadata_eq i hi)
    · simp only [List.length_cons]
      nlinarith only [rcost,finalCost,Nat.zero_le ((B+1)*wordLength cap)]

end Autoformalization.ReLUQuadrature
