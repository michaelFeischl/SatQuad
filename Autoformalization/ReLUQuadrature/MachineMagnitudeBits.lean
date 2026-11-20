module

public import Autoformalization.ReLUQuadrature.MachineMagnitudeBitsSteps

/-! An actual magnitude-register-to-MSB-array program, with separate value and address costs. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Controls changed by the real magnitude producer; wire and gate-arena pointers are preserved. -/
def magnitudeBitsScratch : List ℕ := [4,5,6,7,9,13,15,17,24]

/-- Canonical magnitude bits are computed from register 18 and stored at the address in register 30.
Only the destination addresses are capped; the magnitude has its own quadratic word cost. -/
theorem machineSteps_magnitudeBits (tail : Program) (o : Oracle) (s : MachineState)
    (a base cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (ha : s.memory 18=a) (hbaseReg : s.memory 30=base)
    (hbase : 32 ≤ base) (hend : base+a.bits.length ≤ cap) :
    ∃ result,
      machineSteps (magnitudeBitsPrefix++tail) o (13*a.bits.length+13) s=some result ∧
      result.pc=24 ∧ result.halted=false ∧
      result.memory 13=a.bits.length ∧ result.memory 15=base ∧
      result.memory 4=0 ∧ result.memory 5=base ∧
      result.memory 8=s.memory 8 ∧ result.memory 12=s.memory 12 ∧
      (∀ i : Fin a.bits.length, result.memory (base+i.val)=
        (magnitudeBitWords a)[i.val]'(by rw [magnitudeBitWords_length]; exact i.isLt)) ∧
      (∀ j, j ∉ magnitudeBitsScratch → (j < base ∨ base+a.bits.length ≤ j) →
        result.memory j=s.memory j) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+2000*(wordLength a^2+(a.bits.length+1)*wordLength cap) := by
  obtain ⟨l,hl,hlp,hlh,hl5,hlmem,hli,hla,hlo,hlq,hlqs,hlcost⟩ :=
    machineSteps_magnitude_length tail o s hp hh
  rw [ha] at hl hl5 hlcost
  have hl18 : l.memory 18=a := (hlmem 18 (by decide) (by decide) (by decide)).trans ha
  have hl30 : l.memory 30=base := (hlmem 30 (by decide) (by decide) (by decide)).trans hbaseReg
  let setup := magnitudeBitsSetupResult l
  have hsetup := machineSteps_magnitudeBits_setup tail o l hlp hlh
  let localFrame := {setup with pc:=0,elapsed:=0}
  have h4 : localFrame.memory 4=a.bits.length := by simp [localFrame,setup,magnitudeBitsSetupResult,MachineState.write,hl5]
  have h5 : localFrame.memory 5=base+a.bits.length := by simp [localFrame,setup,magnitudeBitsSetupResult,MachineState.write,hl5,hl30]
  have h6 : localFrame.memory 6=a := by simp [localFrame,setup,magnitudeBitsSetupResult,MachineState.write,hl18]
  obtain ⟨r,hr,hrp,hrh,hr4,hr5,hr6,hr7,hr17,hr24,hrcells,hrmem,hri,hra,hro,hrq,hrqs,hrcost⟩ :=
    machineSteps_bitReferences [] o localFrame a.bits.length base a 0 cap false rfl
      (by exact hlh) h4 h5 h6 (by rfl) (by rfl) hbase hend (by omega)
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hrel,hrelcost⟩ := machineSteps_relocate magnitudeBeforeBits bitReferencesPrefix tail
    14 magnitudeBeforeBits_length o (9*a.bits.length+2) localFrame r hr setup.elapsed
  have hentry : localFrame.relocate 14 setup.elapsed=setup := rfl
  rw [hentry] at hrel
  change machineSteps (magnitudeBitsPrefix++tail) o (9*a.bits.length+2) setup=
    some (r.relocate 14 elapsed) at hrel
  have hframe : ∀ j, j ∉ magnitudeBitsScratch → (j < base ∨ base+a.bits.length ≤ j) →
      r.memory j=s.memory j := by
    intro j hj hout
    simp only [magnitudeBitsScratch,List.mem_cons,not_or] at hj
    rw [hrmem j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hout]
    simp only [localFrame,setup,magnitudeBitsSetupResult,MachineState.write,
      hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.2.2.1,hj.2.2.2.2.2.2.1,
      hj.2.2.2.2.2.2.2.1,hj.2.2.2.2.2.2.2.2,↓reduceIte]
    exact hlmem j hj.1 hj.2.1 hj.2.2.1
  have h13 : r.memory 13=a.bits.length := by
    rw [hrmem 13 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
    simp [localFrame,setup,magnitudeBitsSetupResult,MachineState.write,hl5]
  have h15 : r.memory 15=base := by
    rw [hrmem 15 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
    simp [localFrame,setup,magnitudeBitsSetupResult,MachineState.write,hl30]
  refine ⟨r.relocate 14 elapsed,?_,?_,hrh,h13,h15,hr4,hr5,
    hframe 8 (by decide) (Or.inl (by omega)),hframe 12 (by decide) (Or.inl (by omega)),
    ?_,hframe,?_,?_,?_,?_,?_,?_⟩
  · rw [show 13*a.bits.length+13=(4*a.bits.length+4)+(7+(9*a.bits.length+2)) by omega,
      machineSteps_add,hl,Option.bind_some,machineSteps_add,hsetup,Option.bind_some]
    exact hrel
  · change 14+r.pc=24
    omega
  · intro i
    simpa only [MachineState.relocate,Nat.zero_add,Bool.xor_false,magnitudeBitWords_get] using hrcells i
  · exact hri.trans hli
  · exact hra.trans hla
  · exact hro.trans hlo
  · exact hrq.trans hlq
  · exact hrqs.trans hlqs
  · have hb := bits_length_le_wordLength_of_le (Nat.le_refl a)
    have hw := wordLength_pos a
    have hc := wordLength_pos cap
    have hbc := wordLength_mono (show a.bits.length ≤ cap by omega)
    have hpc := wordLength_mono (show base ≤ cap by omega)
    have hprod : (a.bits.length+1)*wordLength a ≤ 2*wordLength a^2 := by
      nlinarith only [Nat.mul_le_mul_right (wordLength a) hb,hw]
    change elapsed ≤ _
    change r.elapsed ≤ 0+200*(a.bits.length+1)*(wordLength cap+wordLength a) at hrcost
    change elapsed+0 ≤ setup.elapsed+r.elapsed+(9*a.bits.length+2)*(3*wordLength 14) at hrelcost
    rw [show wordLength 14=4 from rfl] at hrelcost
    dsimp only [setup,magnitudeBitsSetupResult,magnitudeBitsSetupCost] at hrelcost
    rw [hl5,hl18,hl30] at hrelcost
    have hscale := Nat.mul_le_mul_left (a.bits.length+1) hc
    have hsquare : wordLength a ≤ wordLength a^2 := by nlinarith only [hw]
    nlinarith only [hrelcost,hrcost,hlcost,hbc,hpc,hprod,hscale,hsquare,hc]

end Autoformalization.ReLUQuadrature
