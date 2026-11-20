module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersRelu
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersWordRecords

/-! Source-width resource absorption and literal contiguous-record observations for layer recursion. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem networkLayers_affine_work_le (n d W B p : ℕ) (hn : n≤W) (hd : d≤W) (hW : 0<W) :
    d*(n+1)*(B*p)≤2*(W^2*(B*p)) := by
  have h := Nat.mul_le_mul hd (show n+1≤2*W by omega)
  have h' := Nat.mul_le_mul_right (B*p) h
  nlinarith only [h']

theorem networkLayers_relu_work_le (d W B p : ℕ) (hd : d≤W)
    (hW : 0<W) (hB : 0<B) (hp : 0<p) :
    (d+1)*(B+1)≤4*(W^2*(B*p)) := by
  have h := Nat.mul_le_mul (show d+1≤2*W by omega) (show B+1≤2*B by omega)
  have h' := Nat.le_mul_of_pos_right (W*B) (Nat.mul_pos hW hp)
  nlinarith only [h,h']

theorem networkLayers_iteration_steps_le (n d W B p steps : ℕ)
    (hn : n≤W) (hd : d≤W) (hW : 0<W) (hB : 0<B) (hp : 0<p)
    (hsteps : steps≤8000*d*(n+1)*(B*p)) :
    steps+1+(20+reluBatchFuel d B+7)≤20000*(W^2*(B*p)) := by
  have ha := networkLayers_affine_work_le n d W B p hn hd hW
  have hr := networkLayers_relu_work_le d W B p hd hW hB hp
  have hf := networkLayers_reluFuel_le d B
  have hk : 0<W^2*(B*p) := Nat.mul_pos (pow_pos hW 2) (Nat.mul_pos hB hp)
  nlinarith only [ha,hr,hf,hsteps,hk]

theorem networkLayers_iteration_cost_le (n d W B p cap : ℕ)
    (hn : n≤W) (hd : d≤W) (hW : 0<W) (hB : 0<B) (hp : 0<p) :
    8000000*d*(n+1)*(B*p)*wordLength cap+40+
      20000*(d+1)*(B+1)*wordLength cap≤20000000*(W^2*(B*p))*wordLength cap := by
  have ha := Nat.mul_le_mul_right (wordLength cap) (networkLayers_affine_work_le n d W B p hn hd hW)
  have hr := Nat.mul_le_mul_right (wordLength cap) (networkLayers_relu_work_le d W B p hd hW hB hp)
  have hk : 0<W^2*(B*p)*wordLength cap :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hW 2) (Nat.mul_pos hB hp)) (wordLength_pos cap)
  nlinarith only [ha,hr,hk]

/-- Join literal actual RAM observations at their true contiguous boundary. -/
theorem memory_reads_append_of_parts (memory : ℕ → ℕ) (G : ℕ) (xs ys : List ℕ)
    (hx : ∀ i : Fin xs.length, memory (G+i.val)=xs[i.val])
    (hy : ∀ i : Fin ys.length, memory (G+xs.length+i.val)=ys[i.val]) :
    ∀ i : Fin (xs++ys).length, memory (G+i.val)=(xs++ys)[i.val] := by
  intro i
  by_cases hi : i.val<xs.length
  · rw [List.getElem_append_left hi]
    exact hx ⟨i.val,hi⟩
  · have hj : i.val-xs.length<ys.length := by have := i.isLt; simp only [List.length_append] at this; omega
    rw [List.getElem_append_right (by omega)]
    have h := hy ⟨i.val-xs.length,hj⟩
    have he : G+xs.length+(i.val-xs.length)=G+i.val := by omega
    simpa only [he] using h

theorem memory_reads_of_list_eq_ofFn (memory : ℕ → ℕ) (G n : ℕ) (xs : List ℕ)
    (h : xs=List.ofFn (fun i : Fin n => memory (G+i.val))) :
    ∀ i : Fin xs.length, memory (G+i.val)=xs[i.val] := by
  intro i
  have hn : xs.length=n := by rw [h,List.length_ofFn]
  have hi : i.val<n := by omega
  have he := congrArg (fun words : List ℕ => words[i.val]?) h
  rw [List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn] at he
  exact (Option.some.inj he).symm

theorem memory_reads_congr (memory : ℕ → ℕ) (G : ℕ) (xs ys : List ℕ) (hxy : xs=ys)
    (h : ∀ i : Fin xs.length, memory (G+i.val)=xs[i.val]) :
    ∀ i : Fin ys.length, memory (G+i.val)=ys[i.val] := by
  cases hxy
  exact h

end Autoformalization.ReLUQuadrature
