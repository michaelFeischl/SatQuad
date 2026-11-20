module

public import Autoformalization.ReLUQuadrature.MachineMemory

/-! Literal arithmetic-progression address tables for the compiler's metadata. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def strideWords : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, value, stride => value::strideWords n (value+stride) stride

theorem strideWords_length (n value stride : ℕ) : (strideWords n value stride).length=n := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih => simp only [strideWords,List.length_cons,ih]

theorem strideWords_get (n value stride : ℕ) (i : Fin n) :
    (strideWords n value stride)[i.val]'(by rw [strideWords_length]; exact i.isLt)=value+stride*i.val := by
  induction n generalizing value with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [strideWords]
    · simp only [strideWords,List.getElem_cons_succ,ih,Fin.val_succ,Nat.mul_add,Nat.mul_one]
      omega

end Autoformalization.ReLUQuadrature
