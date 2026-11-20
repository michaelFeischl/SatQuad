module

public import Autoformalization.ReLUQuadrature.NetworkRecords
public import Autoformalization.ReLUQuadrature.MachineMemory

/-! Exact physical offsets of signed coefficients in the canonical parsed parameter records. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Fixed-length row-major blocks retain each literal cell at its arithmetic offset. -/
theorem flatMap_ofFn_getElem_block {n : ℕ} (f : Fin n → List ℕ) (width : ℕ)
    (hlen : ∀ i, (f i).length=width) (i : Fin n) (j : Fin width) :
    ((List.ofFn f).flatMap id)[width*i.val+j.val]?=(f i)[j.val]? := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [List.ofFn_succ,List.flatMap_cons]
      simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add,id_eq]
      rw [List.getElem?_append_left (by rw [hlen]; exact j.isLt)]
    · rw [List.ofFn_succ,List.flatMap_cons]
      simp only [id_eq,Fin.val_succ,Nat.mul_add,Nat.mul_one]
      rw [List.getElem?_append_right (by rw [hlen]; omega),hlen]
      have he : width*i.val+width+j.val-width=width*i.val+j.val := by omega
      rw [he]
      exact ih (fun k => f k.succ) (fun k => hlen k.succ) i

theorem flatMap_ofFn_blocks {α : Type} {n : ℕ} (f : Fin n → α) (g : α → List ℕ) :
    (List.ofFn f).flatMap g=(List.ofFn fun i => g (f i)).flatMap id := by
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,id_eq]

/-- The signed-pair codec stores its sign in offset0 and its magnitude in offset1. -/
theorem signedParameterWords_get (z : ℤ) (j : Fin 2) :
    (signedParameterWords z)[j.val]?=
      some (if j.val=0 then (decide (z<0)).toNat else z.natAbs) := by
  fin_cases j <;> rfl

/-- Split actual contiguous RAM observations at a literal list boundary. -/
theorem memory_reads_append (memory : ℕ → ℕ) (base : ℕ) (xs ys : List ℕ)
    (hmem : ∀ i : Fin (xs++ys).length, memory (base+i.val)=(xs++ys)[i]) :
    (∀ i : Fin xs.length, memory (base+i.val)=xs[i]) ∧
    (∀ i : Fin ys.length, memory (base+xs.length+i.val)=ys[i]) := by
  constructor
  · intro i
    have h := hmem ⟨i.val,by simp; omega⟩
    simpa only [Fin.getElem_fin,List.getElem_append_left i.isLt] using h
  · intro i
    have h := hmem ⟨xs.length+i.val,by simp⟩
    simpa only [Fin.getElem_fin,List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      Nat.add_assoc] using h

/-- A parsed tag occupies one actual cell before the remainder of the record. -/
theorem memory_reads_cons (memory : ℕ → ℕ) (base tag : ℕ) (xs : List ℕ)
    (hmem : ∀ i : Fin (tag::xs).length, memory (base+i.val)=(tag::xs)[i]) :
    memory base=tag ∧ (∀ i : Fin xs.length, memory (base+1+i.val)=xs[i]) := by
  constructor
  · simpa using hmem ⟨0,by simp⟩
  · intro i
    simpa only [Fin.getElem_fin,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      hmem ⟨i.val+1,by simp⟩

namespace Layer

theorem parameterWords_weight_get {p n m : ℕ+} (A : Layer p n m)
    (i : Fin (m : ℕ)) (j : Fin (n : ℕ)) (d : Fin 2) :
    A.parameterWords[2+2*(i.val*(n : ℕ)+j.val)+d.val]?=
      (signedParameterWords (A.weight i j).val)[d.val]? := by
  let rows : Fin (m : ℕ) → List ℕ := fun i =>
    (List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val).flatMap signedParameterWords
  have hrow : ∀ i, (rows i).length=2*(n : ℕ) := by
    intro i
    simp only [rows,signedParameterWords_list_length,List.length_ofFn]
  have hflat : ((List.ofFn rows).flatMap id).length=(m : ℕ)*(2*(n : ℕ)) := by
    rw [flatMap_length_eq_of_const _ id (2*(n : ℕ)) (by
      intro row hr; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr; exact hrow i),List.length_ofFn]
  have he : A.parameterWords=[(n : ℕ),(m : ℕ)]++(List.ofFn rows).flatMap id++
      (List.ofFn fun i : Fin (m : ℕ) => (A.bias i).val).flatMap signedParameterWords := by
    unfold parameterWords
    rw [flatMap_ofFn_blocks]
  have hindex := Nat.mul_le_mul_right (n : ℕ) (show i.val+1 ≤ (m : ℕ) by omega)
  rw [he,List.getElem?_append_left (by
    simp only [List.length_append,List.length_cons,List.length_nil,hflat]
    nlinarith only [hindex,j.isLt,d.isLt])]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons,List.length_nil]
  have hoff : 2+2*(i.val*(n : ℕ)+j.val)+d.val-(1+(1+0))=
      (2*(n : ℕ))*i.val+(2*j.val+d.val) := by
    have heq : 2+2*(i.val*(n : ℕ)+j.val)+d.val=2+(2*(n : ℕ))*i.val+(2*j.val+d.val) := by ring
    rw [heq]
    omega
  rw [hoff]
  have hcell : 2*j.val+d.val<2*(n : ℕ) := by omega
  rw [flatMap_ofFn_getElem_block rows (2*(n : ℕ)) hrow i ⟨2*j.val+d.val,hcell⟩]
  change ((List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val).flatMap signedParameterWords)[2*j.val+d.val]?=_
  have hmap : (List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val).flatMap signedParameterWords=
      (List.ofFn fun j : Fin (n : ℕ) => signedParameterWords (A.weight i j).val).flatMap id := by
    exact flatMap_ofFn_blocks _ _
  rw [hmap]
  exact flatMap_ofFn_getElem_block _ 2 (fun _ => rfl) j d

/-- Bias pairs follow the complete row-major weight matrix, not each individual row. -/
theorem parameterWords_bias_get {p n m : ℕ+} (A : Layer p n m)
    (i : Fin (m : ℕ)) (d : Fin 2) :
    A.parameterWords[2+2*(m : ℕ)*(n : ℕ)+2*i.val+d.val]?=
      (signedParameterWords (A.bias i).val)[d.val]? := by
  let rows := (List.ofFn fun i : Fin (m : ℕ) =>
    List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val).flatMap
      (fun row => row.flatMap signedParameterWords)
  have hrows : rows.length=2*(m : ℕ)*(n : ℕ) := by
    unfold rows
    rw [flatMap_length_eq_of_const _ _ (2*(n : ℕ)) (by
      intro row hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      rw [signedParameterWords_list_length,List.length_ofFn]),List.length_ofFn]
    ring
  change ([(n : ℕ),(m : ℕ)]++rows++
    (List.ofFn fun i : Fin (m : ℕ) => (A.bias i).val).flatMap signedParameterWords)[_]?=_
  rw [List.getElem?_append_right (by
    simp only [List.length_append,List.length_cons,List.length_nil,hrows]; omega)]
  simp only [List.length_append,List.length_cons,List.length_nil,hrows]
  have hoff : 2+2*(m : ℕ)*(n : ℕ)+2*i.val+d.val-(1+(1+0)+2*(m : ℕ)*(n : ℕ))=
      2*i.val+d.val := by omega
  rw [hoff,flatMap_ofFn_blocks]
  exact flatMap_ofFn_getElem_block _ 2 (fun _ => rfl) i d

/-- Actual RAM observations yield both source weight fields at the computed canonical address. -/
theorem parameterWords_weight_memory {p n m : ℕ+} (A : Layer p n m)
    (memory : ℕ → ℕ) (base : ℕ)
    (hmem : ∀ i : Fin A.parameterWords.length, memory (base+i.val)=A.parameterWords[i])
    (i : Fin (m : ℕ)) (j : Fin (n : ℕ)) (d : Fin 2) :
    memory (base+(2+2*(i.val*(n : ℕ)+j.val)+d.val))=
      if d.val=0 then (decide ((A.weight i j).val<0)).toNat else (A.weight i j).val.natAbs := by
  have h := (A.parameterWords_weight_get i j d).trans (signedParameterWords_get _ d)
  obtain ⟨hb,he⟩ := List.getElem?_eq_some_iff.mp h
  exact (hmem ⟨_,hb⟩).trans he

/-- Actual RAM observations yield both source bias fields after the weight matrix. -/
theorem parameterWords_bias_memory {p n m : ℕ+} (A : Layer p n m)
    (memory : ℕ → ℕ) (base : ℕ)
    (hmem : ∀ i : Fin A.parameterWords.length, memory (base+i.val)=A.parameterWords[i])
    (i : Fin (m : ℕ)) (d : Fin 2) :
    memory (base+(2+2*(m : ℕ)*(n : ℕ)+2*i.val+d.val))=
      if d.val=0 then (decide ((A.bias i).val<0)).toNat else (A.bias i).val.natAbs := by
  have h := (A.parameterWords_bias_get i d).trans (signedParameterWords_get _ d)
  obtain ⟨hb,he⟩ := List.getElem?_eq_some_iff.mp h
  exact (hmem ⟨_,hb⟩).trans he

/-- Both cells of every tagged-record weight pair precede the next layer record. -/
theorem parameterRecord_weight_end_le {p n m : ℕ+} (A : Layer p n m)
    (base : ℕ) (i : Fin (m : ℕ)) (j : Fin (n : ℕ)) :
    base+(3+2*(i.val*(n : ℕ)+j.val))+2≤base+1+A.parameterWords.length := by
  rw [parameterWords_length]
  have hrow := Nat.mul_le_mul_right (n : ℕ) (show i.val+1≤(m : ℕ) by omega)
  nlinarith only [hrow,j.isLt]

/-- Both cells of every tagged-record bias pair precede the next layer record. -/
theorem parameterRecord_bias_end_le {p n m : ℕ+} (A : Layer p n m)
    (base : ℕ) (i : Fin (m : ℕ)) :
    base+(3+2*(m : ℕ)*(n : ℕ)+2*i.val)+2≤base+1+A.parameterWords.length := by
  rw [parameterWords_length]
  omega

/-- Complete parsed layer record, including its actual tag, dimensions and following records. -/
theorem parameterRecord_memory {p n m : ℕ+} (A : Layer p n m)
    (memory : ℕ → ℕ) (base tag : ℕ) (rest : List ℕ)
    (hmem : ∀ i : Fin (tag::(A.parameterWords++rest)).length,
      memory (base+i.val)=(tag::(A.parameterWords++rest))[i]) :
    memory base=tag ∧ memory (base+1)=(n : ℕ) ∧ memory (base+2)=(m : ℕ) ∧
    (∀ i : Fin (m : ℕ), ∀ j : Fin (n : ℕ), ∀ d : Fin 2,
      memory (base+(3+2*(i.val*(n : ℕ)+j.val)+d.val))=
        if d.val=0 then (decide ((A.weight i j).val<0)).toNat else (A.weight i j).val.natAbs) ∧
    (∀ i : Fin (m : ℕ), ∀ d : Fin 2,
      memory (base+(3+2*(m : ℕ)*(n : ℕ)+2*i.val+d.val))=
        if d.val=0 then (decide ((A.bias i).val<0)).toNat else (A.bias i).val.natAbs) ∧
    (∀ i : Fin rest.length, memory (base+1+A.parameterWords.length+i.val)=rest[i]) := by
  obtain ⟨htag,hbody⟩ := memory_reads_cons memory base tag _ hmem
  obtain ⟨hlayer,hrest⟩ := memory_reads_append memory (base+1) A.parameterWords rest
    (by simpa only [Nat.add_assoc] using hbody)
  refine ⟨htag,?_,?_,?_,?_,hrest⟩
  · have h := hlayer ⟨0,by rw [parameterWords_length]; omega⟩
    change memory (base+1+0)=(n : ℕ) at h
    simpa only [Nat.add_zero] using h
  · have h := hlayer ⟨1,by rw [parameterWords_length]; omega⟩
    change memory (base+1+1)=(m : ℕ) at h
    simpa only [Nat.add_assoc] using h
  · intro i j d
    have h := A.parameterWords_weight_memory memory (base+1) hlayer i j d
    rw [show base+1+(2+2*(i.val*(n : ℕ)+j.val)+d.val)=base+(3+2*(i.val*(n : ℕ)+j.val)+d.val) by omega] at h
    exact h
  · intro i d
    have h := A.parameterWords_bias_memory memory (base+1) hlayer i d
    rw [show base+1+(2+2*(m : ℕ)*(n : ℕ)+2*i.val+d.val)=base+(3+2*(m : ℕ)*(n : ℕ)+2*i.val+d.val) by omega] at h
    exact h

end Layer
end Autoformalization.ReLUQuadrature
