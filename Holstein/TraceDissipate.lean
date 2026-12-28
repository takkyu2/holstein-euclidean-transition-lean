module

public import Holstein.HeatDissipate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator
namespace HH
namespace Product

open Word Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {A B : COp I} {a b : ℝ}

theorem dissipative_trace [Nonempty I] (E : I → ℝ) (p : UnitBound A)
    (u : ∀ v, form B v ≤ 0) :
    ‖trace (A * NormedSpace.exp (diagonalC E + B))‖ ≤ traceZ E 1 := by
  have z := split_limit (diagonalC E) B
  have c : Continuous (fun x : COp I => ‖trace (A*x)‖) := by
    unfold trace; simp only [diag_apply]
    fun_prop
  refine le_of_tendsto ((c.tendsto _).comp z) ?_
  filter_upwards [eventually_gt_atTop 0] with n h
  have q : UnitBound (NormedSpace.exp (step n • B)) := by
    exact dissipative fun v => by
      rw [form_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (by unfold step;positivity) (u _)
  have g := repeated_holder E p q n h
  rw [← ray_identity] at g
  exact g

omit [DecidableEq I] in
theorem form_sub (A B : COp I) (v) : form (A-B) v = form A v - form B v := by
  simp only [form,innerC,sub_mulVec,Pi.sub_apply,mul_sub,sum_sub_distrib,Complex.sub_re]

theorem form_unit (v : I → ℂ) : form 1 v = squares v := by
  simp only [form,innerC,one_mulVec,Complex.re_sum,squares,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

theorem form_base (E : I → ℝ) (v : I → ℂ) :
    form (diagonalC E) v = -∑ i, E i * ‖v i‖^2 := by
  simp only [form,innerC,diagonalC,mulVec_diagonal,Complex.re_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re,Complex.mul_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem trace_bound [Nonempty I] (E : I → ℝ) (p : UnitBound A)
    (u : ∀ v, form B v ≤ -(∑ i, E i * ‖v i‖^2) + a * squares v) :
    ‖trace (A * NormedSpace.exp B)‖ ≤ exp a * traceZ E 1 := by
  let C := B - diagonalC E - a • (1 : COp I)
  have t : ∀ v, form C v ≤ 0 := by
    intro v
    unfold C
    rw [form_sub,form_sub,form_base,form_scale,form_unit]
    linarith only [u v]
  have h : NormedSpace.exp B = exp a • NormedSpace.exp (diagonalC E+C) := by
    have e : B = a • (1:COp I)+(diagonalC E+C) := by unfold C;abel
    conv_lhs => rw [e]
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),exp_const,
      Matrix.smul_mul,Matrix.one_mul]
  rw [h,Matrix.mul_smul,Matrix.trace_smul,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (dissipative_trace E p t) (exp_pos _).le

end Product
end HH
