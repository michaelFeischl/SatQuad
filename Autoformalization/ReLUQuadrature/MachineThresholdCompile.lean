module

public import Autoformalization.ReLUQuadrature.MachineThresholdCompileExecution

/-! Actual threshold generation refines the existing circuit, including its entire prior gate prefix. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_thresholdCompile_source (tail : Program) (o : Oracle) {m k : ℕ}
    (c : BooleanCircuit m k) (s : MachineState) (E L R A cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h8 : s.memory 8=c.thresholdLifted.wires)
    (h12 : s.memory 12=A+3*c.gateCount) (h18 : s.memory 18=R)
    (hE : 32≤E) (hm : s.memory E=m) (hk : s.memory (E+1)=k)
    (hL : s.memory (E+8)=L) (hA : s.memory (E+20)=A)
    (hmeta : E+21≤L) (hLA : L+k≤A) (hLR : L+k≤R)
    (hRG : R+k≤A+3*c.gateCount)
    (hGC : A+3*c.gateCount+3+51*k≤cap) (hNC : c.thresholdCircuit.wires≤cap)
    (hrecords : ∀ i (hi : i<c.thresholdLifted.chain.ramWords.length),
      s.memory (A+i)=c.thresholdLifted.chain.ramWords[i])
    (houtputs : ∀ i : Fin k, s.memory (R+i.val)=(c.thresholdLifted.outputs i).val) :
    ∃ r, machineSteps (thresholdCompilePrefix++tail) o (210*k+42) s=some r ∧
      ThresholdCompilePost s r m k L A (A+3*c.gateCount) c.thresholdLifted.wires
        (fun i => (c.thresholdLifted.outputs i).val) ∧
      r.elapsed≤s.elapsed+40000*(k+1)*wordLength cap ∧
      r.memory 17=c.thresholdCircuit.wires ∧ r.memory 18=c.thresholdCircuit.gateCount ∧
      r.memory 20=(c.thresholdCircuit.outputs 0).val ∧
      (∀ i (hi : i<c.thresholdCircuit.chain.ramWords.length),
        r.memory (A+i)=c.thresholdCircuit.chain.ramWords[i]) := by
  have hN : c.thresholdLifted.wires+1+17*k≤cap := by
    simpa only [BooleanCircuit.thresholdCircuit_wires] using hNC
  have hprimary : m+k≤c.thresholdLifted.wires := by
    rw [BooleanCircuit.thresholdLifted_wires]
    omega
  obtain ⟨r,hr,post,hcost⟩ := machineSteps_thresholdCompile tail o s E m k L R A
    (A+3*c.gateCount) c.thresholdLifted.wires cap (fun i => (c.thresholdLifted.outputs i).val)
    hp hh h0 h8 h12 h18 hE hm hk hL hA hmeta hLA (by omega) hLR hRG hprimary hGC hN
    houtputs (by intro i; have hi := (c.thresholdLifted.outputs i).isLt; omega)
  have hlen : c.thresholdLifted.chain.ramWords.length=3*c.gateCount := by
    rw [GateChain.ramWords_length]
    exact congrArg (3*·) (BooleanCircuit.thresholdLifted_gateCount c)
  refine ⟨r,hr,post,hcost,?_,?_,?_,?_⟩
  · exact post.wires_eq.trans (BooleanCircuit.thresholdCircuit_wires c).symm
  · rw [post.gates_eq,←BooleanCircuit.thresholdCircuit_wires]
    have hw : c.thresholdCircuit.wires=(m+k)+c.thresholdCircuit.gateCount :=
      c.thresholdCircuit.chain.wireCount_eq
    omega
  · exact post.output_eq.trans (BooleanCircuit.thresholdCircuit_output_val c).symm
  · intro i hi
    apply Option.some.inj
    rw [←List.getElem?_eq_getElem hi,BooleanCircuit.thresholdCircuit_ramWords]
    by_cases hpre : i<c.thresholdLifted.chain.ramWords.length
    · rw [List.getElem?_append_left hpre,List.getElem?_eq_getElem hpre]
      congr 1
      exact (post.memory_eq (A+i) (not_mem_thresholdCompileScratch _ (by omega))
        (Or.inr (by omega)) (Or.inl (by omega))).trans (hrecords i hpre)
    · rw [List.getElem?_append_right (by omega)]
      have htail : i-c.thresholdLifted.chain.ramWords.length<
          (comparatorWords k c.thresholdLifted.wires (fun j => m+j.val)
            (fun j => (c.thresholdLifted.outputs j).val)).length := by
        rw [BooleanCircuit.thresholdCircuit_ramWords,List.length_append] at hi
        omega
      rw [List.getElem?_eq_getElem htail]
      congr 1
      have he := post.records_eq (i-c.thresholdLifted.chain.ramWords.length) htail
      have haddr : A+3*c.gateCount+(i-c.thresholdLifted.chain.ramWords.length)=A+i := by omega
      rw [haddr] at he
      exact he

end Autoformalization.ReLUQuadrature
