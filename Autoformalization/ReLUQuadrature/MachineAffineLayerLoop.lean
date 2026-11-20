module

public import Autoformalization.ReLUQuadrature.MachineAffineLayerIteration

/-! Actual affine-layer loop exit and public port restoration. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure AffineLayerExitPost (before after : MachineState) (E : ℕ) : Prop where
  pc_eq : after.pc=1145
  halted_eq : after.halted=false
  ports_eq : ∀ pair∈affineLayerRestoreLoads, after.memory pair.1=before.memory (E+pair.2)
  memory_eq : ∀ a, a∉[9,10,11,13,14,15,16,17,19] → after.memory a=before.memory a
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev

/-- Empty remaining count takes the actual branch and every final load; the tail is not executed. -/
theorem machineSteps_affineLayer_exit (tail : Program) (o : Oracle) (s : MachineState) (E cap : ℕ)
    (hp : s.pc=54) (hh : s.halted=false) (h0 : s.memory 0=E)
    (hzero : s.memory (E+39)=0) (hE : 32≤E) (hEC : E+51≤cap)
    (hvalues : ∀ pair∈affineLayerRestoreLoads, s.memory (E+pair.2)≤cap) :
    ∃ result, machineSteps (affineLayerPrefix++tail) o 28 s=some result ∧
      AffineLayerExitPost s result E ∧ result.elapsed≤s.elapsed+2600*wordLength cap := by
  let tested := affineLayerTestResult s
  have keep (a : ℕ) (h13 : a≠13) (h16 : a≠16) : tested.memory a=s.memory a := by
    simp only [tested,affineLayerTestResult,MachineState.write,h13,h16,↓reduceIte]
  have t0 : tested.memory 0=E := (keep 0 (by decide) (by decide)).trans h0
  have tpc : tested.pc=1121 := by simp [tested,affineLayerTestResult,h0,hzero]
  have ht := machineSteps_affineLayer_test affineLayerBeforeLoop
    (affineLayerLoopBody++affineLayerRestore++tail) o s affineLayerBeforeLoop_length hp hh (by omega)
  have offsetBound (pair : ℕ × ℕ) (hp : pair∈affineLayerRestoreLoads) : pair.2≤51 := by
    simp only [affineLayerRestoreLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  let pre := affineLayerBeforeLoop++affineLayerLoopTest++affineLayerLoopBody
  obtain ⟨result,hr,rpc,rhh,rm,rports,ri,ra,ro,rq,rhist,rcost⟩ := machineSteps_affineLayer_restore
    pre tail o tested cap
    (by simp [pre,affineLayerBeforeLoop_length,affineLayerLoopTest_length,affineLayerLoopBody_length])
    tpc hh (by rw [t0]; exact hE)
    (by
      intro pair hp
      refine ⟨?_,?_⟩
      · rw [t0]; have h:=offsetBound pair hp; omega
      · rw [t0,keep _ (by omega) (by omega)]; exact hvalues pair hp)
  refine ⟨result,?_,?_,?_⟩
  · rw [show 28=4+24 from rfl,machineSteps_add]
    have ht' : machineSteps (affineLayerPrefix++tail) o 4 s=some tested := by
      simpa only [affineLayerPrefix_phases,List.append_assoc] using ht
    rw [ht',Option.bind_some]
    simpa only [pre,affineLayerPrefix_phases,List.append_assoc] using hr
  · refine ⟨rpc,rhh,?_,?_,ri,ra,ro,rq,rhist⟩
    · intro pair hp
      rw [rports pair hp,t0,keep _ (by omega) (by omega)]
    · intro a ha
      have h13 : a≠13 := by intro he; subst a; exact ha (by simp)
      have h16 : a≠16 := by intro he; subst a; exact ha (by simp)
      rw [rm,neuronLoadsMemory_outside _ _ _ h16 ?_,keep a h13 h16]
      intro pair hp
      simp only [affineLayerRestoreLoads,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha <;> tauto
  · have w0 := wordLength_mono (show E≤cap by omega)
    have w39 := wordLength_mono (show E+39≤cap by omega)
    have w := wordLength_pos cap
    change result.elapsed≤s.elapsed+affineLayerTestCost s+2400*wordLength cap at rcost
    simp only [affineLayerTestCost,h0,hzero,show wordLength 0=1 from rfl] at rcost
    omega

/-- The literal source batch restricted to a finite, ordered row family. -/
def affineRowsCircuit {p n m : ℕ+} {r : ℕ} (layer : Layer p n m)
    (rows : Fin r → Fin (m : ℕ)) (q B : ℕ) : BooleanCircuit ((n : ℕ)*B) (r*B) :=
  BooleanCircuit.batch ((n : ℕ)*B) B r (fun i => layer.neuronCircuit q B (rows i))

def affineRowsFuel {p n m : ℕ+} {r : ℕ} (layer : Layer p n m)
    (rows : Fin r → Fin (m : ℕ)) (q B : ℕ) : ℕ := ∑ i, affineRowFuel layer (rows i) q B

theorem affineRowsFuel_le {p n m : ℕ+} {r : ℕ} (layer : Layer p n m)
    (rows : Fin r → Fin (m : ℕ)) (q B : ℕ) (hpB : (p : ℕ) ≤ B) :
    affineRowsFuel layer rows q B ≤ 6000*r*((n : ℕ)+1)*(B*(p : ℕ)) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => affineRowFuel_le layer (rows i) q B hpB)
  simpa [affineRowsFuel,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

structure AffineRowsPost {p n m : ℕ+} {r N B : ℕ} (before after : MachineState)
    (layer : Layer p n m) (rows : Fin r → Fin (m : ℕ))
    (wiring : Fin ((n : ℕ)*B) → Fin N) (E P BP q L D Q C G : ℕ) : Prop where
  pc_eq : after.pc=54
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+(affineRowsCircuit layer rows q B).gateCount
  gate_pointer_eq : after.memory 12=G+3*(affineRowsCircuit layer rows q B).gateCount
  weight_eq : after.memory (E+38)=P+2*(r*(n : ℕ))
  bias_eq : after.memory (E+37)=BP+2*r
  destination_eq : after.memory (E+36)=D+r*B
  remaining_eq : after.memory (E+39)=0
  records_eq : ∀ i, i<3*(affineRowsCircuit layer rows q B).gateCount →
    (((affineRowsCircuit layer rows q B).chain.spliceRecords N (fun j => (wiring j).val)).flatMap
      GateRecord.words)[i]? = some (after.memory (G+i))
  outputs_eq : ∀ i : Fin r, ∀ j : Fin B, after.memory (D+i.val*B+j.val)=
    spliceWireIndex ((n : ℕ)*B) N (fun a => (wiring a).val)
      ((affineRowsCircuit layer rows q B).outputs (BooleanCircuit.wordWire i j)).val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) → (i<E+36 ∨ E+51 ≤ i) →
    (i<D ∨ D+r*B ≤ i) → (i<Q ∨ C ≤ i) →
    (i<G ∨ G+3*(affineRowsCircuit layer rows q B).gateCount ≤ i) → after.memory i=before.memory i

/-- Every forward row executes the same literal body; the actual RAM countdown supplies termination. -/
theorem machineSteps_affineLayer_rows (tail : Program) (o : Oracle)
    {p n m : ℕ+} {r N B : ℕ} (layer : Layer p n m) (rows : Fin r → Fin (m : ℕ))
    (wiring : Fin ((n : ℕ)*B) → Fin N) (s : MachineState)
    (E P BP q L D Q T O NT NU SA SB A C G cap : ℕ)
    (hp : s.pc=54) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h20 : s.memory 20=B) (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hL : s.memory (E+8)=L) (hQ : s.memory (E+10)=Q) (hT : s.memory (E+11)=T)
    (hO : s.memory (E+12)=O) (hNT : s.memory (E+13)=NT) (hNU : s.memory (E+14)=NU)
    (hSA : s.memory (E+17)=SA) (hSB : s.memory (E+18)=SB) (hA : s.memory (E+19)=A)
    (hn : s.memory (E+33)=(n : ℕ)) (hD : s.memory (E+36)=D)
    (hBPmeta : s.memory (E+37)=BP) (hPmeta : s.memory (E+38)=P)
    (hcount : s.memory (E+39)=r) (hq : s.memory (E+51)=q) (hrC : r ≤ cap)
    (hbsign : ∀ i : Fin r, s.memory (BP+2*i.val)=(decide ((layer.bias (rows i)).val<0)).toNat)
    (hbmag : ∀ i : Fin r, s.memory (BP+2*i.val+1)=(layer.bias (rows i)).val.natAbs)
    (hsign : ∀ i : Fin r, ∀ j : Fin (n : ℕ), s.memory (P+2*(i.val*(n : ℕ)+j.val))=
      (decide ((layer.weight (rows i) j).val<0)).toNat)
    (hmag : ∀ i : Fin r, ∀ j : Fin (n : ℕ), s.memory (P+2*(i.val*(n : ℕ)+j.val)+1)=
      (layer.weight (rows i) j).val.natAbs)
    (hE : 32 ≤ E) (hP : 32 ≤ P) (hBP : 32 ≤ BP)
    (hPE : P+2*(r*(n : ℕ)) ≤ E) (hBPE : BP+2*r ≤ E)
    (hEL : E+64 ≤ L) (hLD : L+(n : ℕ)*B ≤ D) (hDQ : D+r*B ≤ Q)
    (hQT : Q+((n : ℕ)+1)*B ≤ T) (hTO : T+B ≤ O) (hONT : O+B ≤ NT) (hNTNU : NT+B ≤ NU)
    (hNUSA : NU+2*B ≤ SA) (hSASB : SA+B ≤ SB) (hSBA : SB+B ≤ A)
    (hAC : A+((p : ℕ)+1) ≤ C) (hCG : C ≤ G) (hqB : q ≤ B) (hpB : (p : ℕ) ≤ B)
    (hGC : G+3*(affineRowsCircuit layer rows q B).gateCount ≤ cap)
    (hNC : N+(affineRowsCircuit layer rows q B).gateCount ≤ cap)
    (hinputs : ∀ i : Fin ((n : ℕ)*B), s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (affineLayerPrefix++tail) o (affineRowsFuel layer rows q B) s=some result ∧
      AffineRowsPost s result layer rows wiring E P BP q L D Q C G ∧
      result.elapsed ≤ s.elapsed+7000000*r*((n : ℕ)+1)*(B*(p : ℕ))*wordLength cap := by
  induction r generalizing N s P BP D G with
  | zero =>
    refine ⟨s,?_,?_,?_⟩
    · simp only [affineRowsFuel,Fin.sum_univ_zero,machineSteps]
    · refine ⟨hp,hh,h0,h20,?_,?_,?_,?_,?_,hcount,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
      · simpa [affineRowsCircuit,BooleanCircuit.batch_gateCount] using h8
      · simpa [affineRowsCircuit,BooleanCircuit.batch_gateCount] using h12
      · simpa using hPmeta
      · simpa using hBPmeta
      · simpa using hD
      · intro i hi; simp [affineRowsCircuit,BooleanCircuit.batch_gateCount] at hi
      · intro i; exact i.elim0
      · intros; rfl
    · simp
  | succ r ih =>
    let c := layer.neuronCircuit q B (rows 0)
    let rest := fun i : Fin r => rows i.succ
    have hgate : (affineRowsCircuit layer rows q B).gateCount=
        c.gateCount+(affineRowsCircuit layer rest q B).gateCount := by
      simp only [affineRowsCircuit,BooleanCircuit.batch_gateCount,Fin.sum_univ_succ,c,rest]
    have hPEfirst : P+2*(n : ℕ) ≤ E := by simp only [Nat.succ_mul] at hPE; omega
    have hDQfirst : D+B ≤ Q := by simp only [Nat.succ_mul] at hDQ; omega
    have hDQtail : D+B+r*B ≤ Q := by simp only [Nat.succ_mul] at hDQ; omega
    obtain ⟨u,hu,up,ucost⟩ := machineSteps_affineLayer_row tail o layer (rows 0)
      (GateChain.inputs : GateChain N N) wiring s E P BP q L D Q T O NT NU SA SB A C G (r+1) cap
      hp hh h0 h20 h8 h12 hL hQ hT hO hNT hNU hSA hSB hA hn hD hBPmeta hPmeta hcount hq
      (by omega) hrC (by simpa using hbsign 0) (by simpa using hbmag 0)
      (fun j => by simpa using hsign 0 j) (fun j => by simpa using hmag 0 j)
      hE hP hBP hPEfirst (by omega) hEL hLD hDQfirst hQT hTO hONT hNTNU hNUSA hSASB hSBA hAC hCG hqB hpB
      (by rw [hgate] at hGC; change G+3*c.gateCount ≤ cap; omega)
      (by rw [hgate] at hNC; change N+c.gateCount ≤ cap; omega) hinputs
    have um (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i<E+36 ∨ E+51 ≤ i)
        (hd : i<D ∨ D+B ≤ i) (hw : i<Q ∨ C ≤ i)
        (hg : i<G ∨ G+3*c.gateCount ≤ i) : u.memory i=s.memory i := up.memory_eq i hi hm hd hw hg
    have umeta (off : ℕ) (hoff : off<36 ∨ off=51) : u.memory (E+off)=s.memory (E+off) :=
      um _ (Or.inr (by omega)) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    have uparam (i : ℕ) (hi : 32 ≤ i) (hiE : i<E) : u.memory i=s.memory i :=
      um _ (Or.inr hi) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    have nextBiasSign (i : Fin r) : u.memory (BP+2+2*i.val)=(decide ((layer.bias (rest i)).val<0)).toNat := by
      rw [uparam _ (by omega) (by have hi:=i.isLt; omega)]
      simpa [rest,Fin.val_succ,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hbsign i.succ
    have nextBiasMag (i : Fin r) : u.memory (BP+2+2*i.val+1)=(layer.bias (rest i)).val.natAbs := by
      rw [uparam _ (by omega) (by have hi:=i.isLt; omega)]
      simpa [rest,Fin.val_succ,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hbmag i.succ
    have indexBound (i : Fin r) (j : Fin (n : ℕ)) :
        P+2*(n : ℕ)+2*(i.val*(n : ℕ)+j.val)+1<E := by
      have hmul := Nat.mul_le_mul_right (n : ℕ) (show i.val+1 ≤ r by omega)
      simp only [Nat.add_mul,Nat.one_mul] at hmul
      have hj:=j.isLt
      simp only [Nat.succ_mul] at hPE
      omega
    have nextSign (i : Fin r) (j : Fin (n : ℕ)) :
        u.memory (P+2*(n : ℕ)+2*(i.val*(n : ℕ)+j.val))=(decide ((layer.weight (rest i) j).val<0)).toNat := by
      rw [uparam _ (by omega) (by have h:=indexBound i j; omega)]
      simpa [rest,Fin.val_succ,Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hsign i.succ j
    have nextMag (i : Fin r) (j : Fin (n : ℕ)) :
        u.memory (P+2*(n : ℕ)+2*(i.val*(n : ℕ)+j.val)+1)=(layer.weight (rest i) j).val.natAbs := by
      rw [uparam _ (by omega) (indexBound i j)]
      simpa [rest,Fin.val_succ,Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hmag i.succ j
    let nextWiring := fun i => (wiring i).castAdd c.gateCount
    have nextInput (i : Fin ((n : ℕ)*B)) : u.memory (L+i.val)=(nextWiring i).val := by
      have hi:=i.isLt
      rw [um _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))]
      exact hinputs i
    obtain ⟨result,hr,rp,rcost⟩ := ih rest nextWiring u (P+2*(n : ℕ)) (BP+2) (D+B) (G+3*c.gateCount)
      up.pc_eq up.halted_eq up.base_eq up.width_eq up.wire_eq up.gate_pointer_eq
      ((umeta 8 (Or.inl (by decide))).trans hL) ((umeta 10 (Or.inl (by decide))).trans hQ)
      ((umeta 11 (Or.inl (by decide))).trans hT) ((umeta 12 (Or.inl (by decide))).trans hO)
      ((umeta 13 (Or.inl (by decide))).trans hNT) ((umeta 14 (Or.inl (by decide))).trans hNU)
      ((umeta 17 (Or.inl (by decide))).trans hSA) ((umeta 18 (Or.inl (by decide))).trans hSB)
      ((umeta 19 (Or.inl (by decide))).trans hA) ((umeta 33 (Or.inl (by decide))).trans hn)
      up.destination_eq up.bias_eq up.weight_eq (by simpa using up.remaining_eq)
      ((umeta 51 (Or.inr rfl)).trans hq) (by omega) nextBiasSign nextBiasMag nextSign nextMag
      (by omega) (by omega) (by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hPE)
      (by omega) (by omega) (by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hDQ)
      (by omega) (by rw [hgate] at hGC; omega) (by rw [hgate] at hNC; omega) nextInput
    have fm (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hm : i<E+36 ∨ E+51 ≤ i)
        (hd : i<D ∨ D+(r+1)*B ≤ i) (hw : i<Q ∨ C ≤ i)
        (hg : i<G ∨ G+3*(affineRowsCircuit layer rows q B).gateCount ≤ i) : result.memory i=s.memory i := by
      simp only [Nat.succ_mul] at hd
      rw [hgate] at hg
      rw [rp.memory_eq i hi hm (by omega) hw (by omega)]
      exact um i hi hm (by omega) hw (by omega)
    refine ⟨result,?_,?_,?_⟩
    · rw [affineRowsFuel,Fin.sum_univ_succ,machineSteps_add,hu,Option.bind_some]
      exact hr
    · refine ⟨rp.pc_eq,rp.halted_eq,rp.base_eq,rp.width_eq,?_,?_,?_,?_,?_,rp.remaining_eq,?_,?_,
        rp.input_eq.trans up.input_eq,rp.answer_eq.trans up.answer_eq,rp.output_eq.trans up.output_eq,
        rp.query_eq.trans up.query_eq,rp.history_eq.trans up.history_eq,fm⟩
      · rw [rp.wire_eq,hgate]; omega
      · rw [rp.gate_pointer_eq,hgate]; omega
      · rw [rp.weight_eq]; ring
      · rw [rp.bias_eq]; omega
      · rw [rp.destination_eq,Nat.succ_mul]; omega
      · intro i hi
        rw [hgate] at hi
        simp only [affineRowsCircuit,BooleanCircuit.batch_cons_spliceRecords,List.flatMap_append]
        by_cases hfirst : i<3*c.gateCount
        · rw [List.getElem?_append_left (by rw [spliceRecords_words_length]; exact hfirst)]
          have he:=up.records_eq i hfirst
          simp only [GateChain.ramWords,GateChain.splice_records,List.flatMap_append] at he
          change ((([] : List ℕ)++(c.chain.spliceRecords N (fun j => (wiring j).val)).flatMap GateRecord.words)[0+i]?)=_ at he
          simp only [List.nil_append,Nat.zero_add] at he
          rw [he]
          exact congrArg some (rp.memory_eq (G+i) (Or.inr (by omega)) (Or.inr (by omega))
            (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))).symm
        · rw [List.getElem?_append_right (by rw [spliceRecords_words_length]; change 3*c.gateCount ≤ i; omega),spliceRecords_words_length]
          have he:=rp.records_eq (i-3*c.gateCount) (by omega)
          change (((affineRowsCircuit layer rest q B).chain.spliceRecords (N+c.gateCount)
            (fun j => (wiring j).val)).flatMap GateRecord.words)[i-3*c.gateCount]?=_ at he
          change (((affineRowsCircuit layer rest q B).chain.spliceRecords (N+c.gateCount)
            (fun j => (wiring j).val)).flatMap GateRecord.words)[i-3*c.gateCount]?=_
          rw [he]
          exact congrArg (fun a => some (result.memory a)) (by omega)
      · intro i j
        refine Fin.cases ?_ (fun a => ?_) i
        · rw [show (0 : Fin (r+1)).val=0 from rfl,Nat.zero_mul,Nat.add_zero]
          rw [rp.memory_eq (D+j.val) (Or.inr (by omega)) (Or.inr (by omega))
            (Or.inl (by have hj:=j.isLt; omega)) (Or.inl (by have hj:=j.isLt; omega))
            (Or.inl (by have hj:=j.isLt; omega)),up.outputs_eq j,GateChain.splice_wire_val]
          exact (BooleanCircuit.batch_output_index_zero ((n : ℕ)*B) B r N
            (fun i => layer.neuronCircuit q B (rows i)) (fun a => (wiring a).val) j).symm
        · have he:=rp.outputs_eq a j
          rw [affineRowsCircuit,BooleanCircuit.batch_output_index_succ]
          simpa only [affineRowsCircuit,Fin.val_succ,Nat.add_mul,Nat.one_mul,Nat.add_assoc,
            Nat.add_comm,Nat.add_left_comm,nextWiring,Fin.val_castAdd,rest] using he
    · simp only [Nat.mul_succ] at *
      nlinarith only [ucost,rcost]

end Autoformalization.ReLUQuadrature
