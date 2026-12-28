module

public import Holstein.BendConserve

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (g : E → V × V) (q : E → ℂ) (z : V → Sew.Tag)


theorem backward (o : Layout W) (x y : W) (n : ℂ) :
    changeHop K o x y (-n) = (changeHop K o x y n)ᵀ := by
  have f {I : Type} (A : Op I) : (complexify A)ᵀ = complexify Aᵀ := rfl
  simp only [f,changeHop,Fintype.sum_bool,arrow,ite_true,Bool.false_eq_true,ite_false,
    pulse_neg,Bool.not_true,Bool.not_false,transpose_add,transpose_smul,
    transpose_mul,transpose_transpose]
  rw [add_comm]

theorem inverse (o : Layout (Atom V S.m)) :
    matrix S g (-q) o = (matrix S g q o)ᵀ := by
  have y : (complexify (body S g o))ᵀ = complexify (body S g o) := by
    exact congrArg complexify (Marks.symmetry S g o)
  simp only [matrix,transpose_add,transpose_smul,y,sumHop,channel,Pi.neg_apply,
    backward,transpose_sum]

theorem uniform (α : ℝ) : entry S g q (Marks.rotate α ∘ z) = entry S g q z := by
  simp only [entry,trace,diag_apply,Matrix.mul_apply,Marks.move]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases b : NormedSpace.exp (matrix S g q (seq _)) j i = 0
  · rw [b,mul_zero,mul_zero]
  rw [conserved _ _ _ _ b,sub_self,Marks.character,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul]

theorem reversal {v : ℝ} (a : Marks.RealTilt v z) :
    entry S g (-q) (Join.mirror ∘ z) = entry S g q z := by
  rw [entry,entry,inverse,Matrix.exp_transpose]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases b : NormedSpace.exp (matrix S g q (seq _)) j i = 0
  · rw [b,mul_zero,mul_zero]
  rw [← bar_pad,Marks.adjoint _ _ _ _ a,conserved _ _ _ _ b,sub_self,Marks.character,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]

end Bend
end HH
