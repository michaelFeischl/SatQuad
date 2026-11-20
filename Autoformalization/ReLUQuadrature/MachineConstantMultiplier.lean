module

public import Autoformalization.ReLUQuadrature.MachineConstantMultiplierLoop
public import Autoformalization.ReLUQuadrature.MachineMagnitudeBits

/-! Actual source zero-word initialization followed by the complete high-to-low coefficient loop. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Generate the original constantMultiplier circuit from a real stored MSB-first digit list. -/
theorem machineSteps_constantMultiplier_core (tail : Program) (o : Oracle) {m n B : ℕ}
    (base : GateChain m n) (wiring : Fin B → Fin n) (bits : List Bool)
    (s : MachineState) (L T O A G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hOmem : s.memory 31=O) (hcount : s.memory 13=bits.length) (hptr : s.memory 15=A)
    (hvmem : s.memory 8=n) (hGmem : s.memory 12=G)
    (hL : 32 ≤ L) (hT : 32 ≤ T) (hO : 32 ≤ O) (hA : 32 ≤ A)
    (hLG : L+B ≤ G) (hTG : T+B ≤ G) (hOG : O+B ≤ G) (hAG : A+bits.length ≤ G)
    (hLT : L+B ≤ T ∨ T+B ≤ L) (hOL : O+B ≤ L ∨ L+B ≤ O)
    (hOT : O+B ≤ T ∨ T+B ≤ O)
    (hAT : A+bits.length ≤ T ∨ T+B ≤ A) (hAO : A+bits.length ≤ O ∨ O+B ≤ A)
    (hGC : G+3+3*multiplierRemainingGates B bits ≤ cap)
    (hvC : n+1+multiplierRemainingGates B bits ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val)
    (hbits : ∀ i : Fin bits.length, s.memory (A+i.val)=bits[i.val].toNat) :
    ∃ result, machineSteps (constantMultiplierMachinePrefix++tail) o
        (5*B+16+constantMultiplierLoopFuel B bits) s=some result ∧
      ConstantMultiplierCorePost s result base wiring bits L T O A G ∧
      result.elapsed ≤ s.elapsed+52000*(B+1)*(bits.length+1)*wordLength cap := by
  obtain ⟨z,hzrun,zpc,zh,z8,z12,ztable,zgate,zi,za,zo,zq,zhist,zmem,zcost⟩ :=
    machineSteps_constantMultiplier_zeroWord tail o s B T G n cap hp hh hBmem hTmem hvmem hGmem
      hT hTG (by omega) (by omega)
  have zm (i : ℕ) (hi : i∉constantMultiplierScratch) (htab : i<T ∨ T+B ≤ i)
      (hrec : i<G ∨ G+3 ≤ i) : z.memory i=s.memory i := by
    apply zmem i _ htab hrec
    simp only [constantMultiplierScratch,multiplierScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp only [constantMultiplierInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
    omega
  have zmeta (i : ℕ) (hi : i∈[13,15,18,19,20,23,30,31]) : z.memory i=s.memory i := by
    have hlo : i<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    apply zmem i _ (Or.inl (by omega)) (Or.inl (by omega))
    simp only [constantMultiplierInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  have zinput (i : Fin B) : z.memory (L+i.val)=(wiring i).val := by
    rw [zm _ (not_mem_constantMultiplierScratch _ (by omega)) (by omega) (Or.inl (by omega))]
    exact hinputs i
  have zbits (i : Fin bits.length) : z.memory (A+i.val)=bits[i.val].toNat := by
    rw [zm _ (not_mem_constantMultiplierScratch _ (by omega)) (by omega) (Or.inl (by omega))]
    exact hbits i
  have zprev (i : Fin B) : z.memory (T+i.val)=
      ((base.splice (BooleanCircuit.zeroWord B).chain wiring).2 ((BooleanCircuit.zeroWord B).outputs i)).val := by
    rw [base.splice_zeroWord_output wiring i]
    exact ztable i
  have hzcount : (BooleanCircuit.zeroWord B).gateCount=1 := rfl
  obtain ⟨result,hr,post,hcost⟩ := machineSteps_constantMultiplier_loop tail o base wiring bits
    (BooleanCircuit.zeroWord B) z L T O A (G+3) cap zpc zh
    ((zmeta 19 (by simp)).trans hLmem) ((zmeta 20 (by simp)).trans hBmem)
    ((zmeta 23 (by simp)).trans hTmem) ((zmeta 31 (by simp)).trans hOmem)
    ((zmeta 13 (by simp)).trans hcount) ((zmeta 15 (by simp)).trans hptr)
    (by simpa only [hzcount] using z8) z12 hL hT hO hA (by omega) (by omega) (by omega) (by omega)
    hLT hOL hOT hAT hAO hGC (by simpa only [hzcount] using hvC) zinput zprev zbits
  have fm (i : ℕ) (hi : i∉constantMultiplierScratch)
      (hrec : i<G ∨ G+3+3*multiplierRemainingGates B bits ≤ i)
      (htab : i<T ∨ T+B ≤ i) (hout : i<O ∨ O+B ≤ i) : result.memory i=s.memory i := by
    rw [post.memory_eq i hi (by omega) htab hout]
    exact zm i hi htab (by omega)
  have hsource : bits.foldl (fun d bit => BooleanCircuit.multiplierStep bit d) (BooleanCircuit.zeroWord B)=
      BooleanCircuit.constantMultiplier B bits.reverse := by
    simpa only [List.reverse_reverse] using BooleanCircuit.constantMultiplier_foldl_reverse B bits.reverse
  have hzlength : (base.splice (BooleanCircuit.zeroWord B).chain wiring).1.ramWords.length=base.ramWords.length+3 := by
    rw [GateChain.splice_zeroWord_ramWords]
    simp
  refine ⟨result,?_,?_,?_⟩
  · rw [machineSteps_add,hzrun,Option.bind_some]
    exact hr
  · refine ⟨post.pc_eq,post.halted_eq,post.remaining_eq,post.bits_pointer_eq,
      (by simpa only [hzcount] using post.wire_eq),post.pointer_eq,
      post.current_pointer_eq,post.spare_pointer_eq,?_,?_,post.input_table_eq,post.bits_table_eq,?_,?_,
      post.input_eq.trans zi,post.answer_eq.trans za,post.output_eq.trans zo,
      post.query_eq.trans zq,post.history_eq.trans zhist,fm⟩
    · intro i hi
      rw [← hsource]
      by_cases hi3 : i<3
      · rw [base.splice_multiplier_foldl_prefix_get (BooleanCircuit.zeroWord B) wiring bits
          (base.ramWords.length+i) (by rw [hzlength]; omega),GateChain.splice_zeroWord_ramWords,
          List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        have hzero : result.memory (G+i)=0 := by
          rw [post.memory_eq _ (not_mem_constantMultiplierScratch _ (by omega)) (Or.inl (by omega))
            (Or.inr (by omega)) (Or.inr (by omega))]
          exact zgate ⟨i,hi3⟩
        rw [hzero]
        interval_cases i <;> rfl
      · have he := post.records_eq (i-3) (by omega)
        rw [hzlength] at he
        have hindex : base.ramWords.length+3+(i-3)=base.ramWords.length+i := by omega
        have haddr : G+3+(i-3)=G+i := by omega
        rw [hindex,haddr] at he
        exact he
    · intro i
      rw [← hsource]
      exact post.outputs_eq i
    · intro i
      rw [post.headers_eq]
      have hi := i.isLt
      apply zmem _ _ (Or.inl (by omega)) (Or.inl (by omega))
      simp only [constantMultiplierInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    · intro i hi
      rw [post.metadata_eq i hi]
      apply zmeta i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      omega
  · nlinarith only [hcost,zcost,Nat.zero_le ((B+1)*bits.length*wordLength cap)]

/-- The whole generator computes its own canonical coefficient array before running the core. -/
def unsignedMultiplierPrefix : Program := magnitudeBitsPrefix++relocateProgram 24 constantMultiplierMachinePrefix

theorem unsignedMultiplierPrefix_length : unsignedMultiplierPrefix.length=277 := by
  simp [unsignedMultiplierPrefix,magnitudeBitsPrefix_length,constantMultiplierMachinePrefix_length]

def unsignedMultiplierScratch : List ℕ := 17::constantMultiplierScratch

theorem constantMultiplier_gateCount_msb (B a : ℕ) :
    (BooleanCircuit.constantMultiplier B a.bits).gateCount=1+multiplierRemainingGates B a.bits.reverse := by
  rw [← BooleanCircuit.constantMultiplier_foldl_reverse B a.bits,
    BooleanCircuit.multiplier_foldl_gateCount]
  rfl

/-- Exact externally visible result of the fixed magnitude-to-circuit program. -/
structure UnsignedMultiplierPost {m n B : ℕ} (before after : MachineState)
    (base : GateChain m n) (wiring : Fin B → Fin n) (a L T O A G : ℕ) : Prop where
  pc_eq : after.pc=277
  halted_eq : after.halted=false
  remaining_eq : after.memory 13=0
  bits_pointer_eq : after.memory 15=A+a.bits.length
  wire_eq : after.memory 8=n+(BooleanCircuit.constantMultiplier B a.bits).gateCount
  pointer_eq : after.memory 12=G+3*(BooleanCircuit.constantMultiplier B a.bits).gateCount
  current_pointer_eq : after.memory 23=(multiplierTables a.bits.reverse T O).1
  spare_pointer_eq : after.memory 31=(multiplierTables a.bits.reverse T O).2
  records_eq : ∀ i, i<3*(BooleanCircuit.constantMultiplier B a.bits).gateCount →
    (base.splice (BooleanCircuit.constantMultiplier B a.bits).chain wiring).1.ramWords[base.ramWords.length+i]? =
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory (after.memory 23+i.val)=
    ((base.splice (BooleanCircuit.constantMultiplier B a.bits).chain wiring).2
      ((BooleanCircuit.constantMultiplier B a.bits).outputs i)).val
  input_table_eq : ∀ i : Fin B, after.memory (L+i.val)=(wiring i).val
  bits_table_eq : ∀ i : Fin a.bits.length, after.memory (A+i.val)=
    (magnitudeBitWords a)[i.val]'(by rw [magnitudeBitWords_length]; exact i.isLt)
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  metadata_eq : ∀ i∈[18,19,20,30], after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i∉unsignedMultiplierScratch →
    (i<G ∨ G+3*(BooleanCircuit.constantMultiplier B a.bits).gateCount ≤ i) →
    (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) → (i<A ∨ A+a.bits.length ≤ i) →
    after.memory i=before.memory i

/-- No canonical-bit premise: the actual register magnitude is read and converted by the same fixed program. -/
theorem machineSteps_unsignedMultiplier (tail : Program) (o : Oracle) {m n B : ℕ}
    (base : GateChain m n) (wiring : Fin B → Fin n) (s : MachineState) (a L T O A G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hamem : s.memory 18=a) (hLmem : s.memory 19=L) (hBmem : s.memory 20=B)
    (hTmem : s.memory 23=T) (hOmem : s.memory 31=O) (hAmem : s.memory 30=A)
    (hvmem : s.memory 8=n) (hGmem : s.memory 12=G)
    (hL : 32 ≤ L) (hT : 32 ≤ T) (hO : 32 ≤ O) (hA : 32 ≤ A)
    (hLG : L+B ≤ G) (hTG : T+B ≤ G) (hOG : O+B ≤ G) (hAG : A+a.bits.length ≤ G)
    (hLT : L+B ≤ T ∨ T+B ≤ L) (hOL : O+B ≤ L ∨ L+B ≤ O) (hOT : O+B ≤ T ∨ T+B ≤ O)
    (hAL : A+a.bits.length ≤ L ∨ L+B ≤ A)
    (hAT : A+a.bits.length ≤ T ∨ T+B ≤ A) (hAO : A+a.bits.length ≤ O ∨ O+B ≤ A)
    (hGC : G+3*(BooleanCircuit.constantMultiplier B a.bits).gateCount ≤ cap)
    (hvC : n+(BooleanCircuit.constantMultiplier B a.bits).gateCount ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (unsignedMultiplierPrefix++tail) o
        (13*a.bits.length+13+(5*B+16+constantMultiplierLoopFuel B a.bits.reverse)) s=some result ∧
      UnsignedMultiplierPost s result base wiring a L T O A G ∧
      result.elapsed ≤ s.elapsed+2000*wordLength a^2+
        100000*(B+1)*(a.bits.length+1)*wordLength cap := by
  obtain ⟨p,hprun,ppc,ph,p13,p15,_,_,p8,p12,pbits,pmem,pi,pa,po,pq,phist,pcost⟩ :=
    machineSteps_magnitudeBits (relocateProgram 24 constantMultiplierMachinePrefix++tail) o s a A cap
      hp hh hamem hAmem hA (by omega)
  have producerRun : machineSteps (unsignedMultiplierPrefix++tail) o (13*a.bits.length+13) s=some p := by
    simpa only [unsignedMultiplierPrefix,List.append_assoc] using hprun
  have pmeta (i : ℕ) (hi : i∈[18,19,20,23,30,31]) : p.memory i=s.memory i := by
    have hlo : i<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    apply pmem i _ (Or.inl (by omega))
    simp only [magnitudeBitsScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  let localFrame := {p with pc:=0,elapsed:=0}
  have pinput (i : Fin B) : localFrame.memory (L+i.val)=(wiring i).val := by
    change p.memory (L+i.val)=_
    rw [pmem _ (by
      simp only [magnitudeBitsScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega) (by omega)]
    exact hinputs i
  have pcanonical (i : Fin a.bits.reverse.length) : localFrame.memory (A+i.val)=a.bits.reverse[i.val].toNat := by
    have he := pbits ⟨i.val,by simpa using i.isLt⟩
    simpa only [magnitudeBitWords,List.getElem_map] using he
  obtain ⟨r,hr,post,rcost⟩ := machineSteps_constantMultiplier_core [] o base wiring a.bits.reverse
    localFrame L T O A G cap rfl ph
    ((pmeta 19 (by simp)).trans hLmem) ((pmeta 20 (by simp)).trans hBmem)
    ((pmeta 23 (by simp)).trans hTmem) ((pmeta 31 (by simp)).trans hOmem)
    (by simpa only [List.length_reverse] using p13) p15 (p8.trans hvmem) (p12.trans hGmem)
    hL hT hO hA hLG hTG hOG (by simpa only [List.length_reverse] using hAG) hLT hOL hOT
    (by simpa only [List.length_reverse] using hAT) (by simpa only [List.length_reverse] using hAO)
    (by rw [constantMultiplier_gateCount_msb] at hGC; omega)
    (by rw [constantMultiplier_gateCount_msb] at hvC; omega) pinput pcanonical
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hGlobal,hReloc⟩ := machineSteps_relocate magnitudeBitsPrefix constantMultiplierMachinePrefix
    tail 24 magnitudeBitsPrefix_length o (5*B+16+constantMultiplierLoopFuel B a.bits.reverse)
    localFrame r hr p.elapsed
  have hentry : localFrame.relocate 24 p.elapsed=p := by
    change {p with pc:=24}=p
    rw [← ppc]
  rw [hentry] at hGlobal
  let result := r.relocate 24 elapsed
  have coreRun : machineSteps (unsignedMultiplierPrefix++tail) o
      (5*B+16+constantMultiplierLoopFuel B a.bits.reverse) p=some result := hGlobal
  have fm (i : ℕ) (hi : i∉unsignedMultiplierScratch)
      (hrec : i<G ∨ G+3*(BooleanCircuit.constantMultiplier B a.bits).gateCount ≤ i)
      (htab : i<T ∨ T+B ≤ i) (hout : i<O ∨ O+B ≤ i) (harr : i<A ∨ A+a.bits.length ≤ i) :
      result.memory i=s.memory i := by
    have hcs : i∉constantMultiplierScratch :=
      (show i≠17 ∧ i∉constantMultiplierScratch from by
        simpa only [unsignedMultiplierScratch,List.mem_cons,not_or] using hi).2
    change r.memory i=s.memory i
    rw [post.memory_eq i hcs (by rw [constantMultiplier_gateCount_msb] at hrec; omega) htab hout]
    change p.memory i=s.memory i
    apply pmem i _ harr
    simp only [unsignedMultiplierScratch,constantMultiplierScratch,multiplierScratch,
      List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp only [magnitudeBitsScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
    omega
  refine ⟨result,?_,?_,?_⟩
  · rw [machineSteps_add,producerRun,Option.bind_some]
    exact coreRun
  · refine ⟨?_,post.halted_eq,post.remaining_eq,?_,?_,?_,post.current_pointer_eq,post.spare_pointer_eq,
      ?_,?_,post.input_table_eq,?_,?_,?_,post.input_eq.trans pi,post.answer_eq.trans pa,
      post.output_eq.trans po,post.query_eq.trans pq,post.history_eq.trans phist,fm⟩
    · change 24+r.pc=277
      rw [post.pc_eq]
    · change r.memory 15=A+a.bits.length
      simpa only [List.length_reverse] using post.bits_pointer_eq
    · change r.memory 8=_
      rw [post.wire_eq,constantMultiplier_gateCount_msb]
      omega
    · change r.memory 12=_
      rw [post.pointer_eq,constantMultiplier_gateCount_msb]
      omega
    · intro i hi
      have he := post.records_eq i (by rw [constantMultiplier_gateCount_msb] at hi; omega)
      change (base.splice (BooleanCircuit.constantMultiplier B a.bits.reverse.reverse).chain wiring).1.ramWords[
        base.ramWords.length+i]? = some (r.memory (G+i)) at he
      rw [List.reverse_reverse] at he
      exact he
    · intro i
      change r.memory (r.memory 23+i.val)=_
      rw [post.current_pointer_eq]
      have he := post.outputs_eq i
      change r.memory ((multiplierTables a.bits.reverse T O).1+i.val)=
        ((base.splice (BooleanCircuit.constantMultiplier B a.bits.reverse.reverse).chain wiring).2
          ((BooleanCircuit.constantMultiplier B a.bits.reverse.reverse).outputs i)).val at he
      rw [List.reverse_reverse] at he
      exact he
    · intro i
      have he := post.bits_table_eq ⟨i.val,by simp⟩
      simpa only [magnitudeBitWords,List.getElem_map,result,MachineState.relocate] using he
    · intro i
      rw [show result.memory i.val=r.memory i.val from rfl,post.headers_eq]
      apply pmem _ _ (Or.inl (by have hi := i.isLt; omega))
      have hi := i.isLt
      simp only [magnitudeBitsScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    · intro i hi
      change r.memory i=s.memory i
      rw [post.metadata_eq i hi]
      apply pmeta i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      omega
  · have hK := wordLength_pos cap
    have hFuel := constantMultiplierLoopFuel_le B a.bits.reverse
    simp only [List.length_reverse] at hFuel rcost
    have hf : 5*B+16+constantMultiplierLoopFuel B a.bits.reverse ≤ 300*(B+1)*(a.bits.length+1) := by
      nlinarith only [hFuel,Nat.zero_le (B*a.bits.length)]
    have hFw := Nat.le_mul_of_pos_right (300*(B+1)*(a.bits.length+1)) hK
    change r.elapsed ≤ 0+52000*(B+1)*(a.bits.length+1)*wordLength cap at rcost
    change elapsed+0 ≤ p.elapsed+r.elapsed+
      (5*B+16+constantMultiplierLoopFuel B a.bits.reverse)*(3*wordLength 24) at hReloc
    rw [show wordLength 24=5 from rfl] at hReloc
    change elapsed ≤ _
    nlinarith only [pcost,rcost,hReloc,hf,hFw,Nat.zero_le (B*(a.bits.length+1)*wordLength cap)]

end Autoformalization.ReLUQuadrature
