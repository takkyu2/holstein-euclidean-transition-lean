module

public import Holstein.PortRead
public import Holstein.Sesqui

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I : Type} [Fintype I] {A : COp I} {a : ℝ}

theorem real_self (v : I → ℂ) : (innerC v v).re = squares v := by
  simp only [innerC,Complex.re_sum,squares]
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem op_control (e : Control A a) : OpBound A a := by
  refine ⟨e.1,fun v => ?_⟩
  let y := A *ᵥ v
  by_cases g : squares y = 0
  · exact g.le.trans (mul_nonneg (sq_nonneg _) (sq_nn _))
  have h := ((real_self y).symm.le.trans (Complex.re_le_norm _)).trans (e.2 y v)
  have j := pow_le_pow_left₀ (sq_nn _) h 2
  rw [mul_pow,mul_pow,length_sq,length_sq,sq (squares y)] at j
  exact le_of_mul_le_mul_left (j.trans_eq (by ring)) (lt_of_le_of_ne (sq_nn _) (Ne.symm g))

theorem op_diag [DecidableEq I] (d : I → ℂ) (p : 0 ≤ a) (h : ∀ i, ‖d i‖ ≤ a) :
    OpBound (diagonal d) a := by
  refine ⟨p,fun v => ?_⟩
  rw [squares,squares,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) _) (sq_nonneg _)

theorem op_scale (e : OpBound A a) (z : ℂ) : OpBound (z • A) (‖z‖*a) :=
  op_control ((control_op e).scale z)

theorem op_sum {J : Type} {s : Finset J} {f : J → COp I} {g : J → ℝ}
    (e : ∀ j ∈ s, OpBound (f j) (g j)) : OpBound (∑ j ∈ s, f j) (∑ j ∈ s, g j) :=
  op_control (Control.sum fun j h => control_op (e j h))

end Product
end HH
