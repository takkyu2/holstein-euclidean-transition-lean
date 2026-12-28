module

public import Holstein.SplitSpace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J] {e : I → J}

open scoped Classical

theorem heat_split (h : Function.Injective e) (E : J → ℝ) (A : COp J) :
    NormedSpace.exp (separated e E A) =
      embedC e (NormedSpace.exp (diagonalC (E ∘ e) + A.submatrix e e)) +
      exterior e * ray E 1 := by
  let H := NormedSpace.exp (separated e E A)
  have g := heat_pass (in_block h E A)
  have p := heat_pass (out_block e E A)
  have k : NormedSpace.exp (diagonalC E) = ray E 1 := by simpa using ray_identity E 1
  rw [k] at p
  calc
    _ = H * (inclusion e * (inclusion e)ᵀ + exterior e) := by rw [split_identity h,Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_add,← Matrix.mul_assoc];unfold H;rw [g,p];rfl

theorem split_trace (h : Function.Injective e) (E : J → ℝ) (A F : COp J) :
    trace (F * NormedSpace.exp (separated e E A)) =
    trace (F.submatrix e e * NormedSpace.exp (diagonalC (E ∘ e) + A.submatrix e e)) +
    trace (F * (exterior e * ray E 1)) := by
  rw [heat_split h,Matrix.mul_add,trace_add,embedC]
  congr 1
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,inc_compress]

omit [Nonempty I] [Nonempty J] [DecidableEq I] in
theorem split_tail (e : I → J) (E : J → ℝ) {F : COp J} (p : UnitBound F) {s : ℝ}
    (high : ∀ j, j ∉ Set.range e → s ≤ E j / 2) :
    ‖trace (F * (exterior e * ray E 1))‖ ≤ exp (-s) * traceZ (fun j => E j / 2) 1 := by
  rw [← Matrix.mul_assoc,exterior,ray,trace,traceZ,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [diag_apply,mul_diagonal,mul_diagonal]
  by_cases k : i ∈ Set.range e
  · rw [ite_eq_left k,mul_zero,zero_mul,norm_zero]
    exact mul_nonneg (exp_pos _).le (exp_pos _).le
  rw [ite_eq_right k,mul_one,norm_mul,← exp_add,← Complex.ofReal_one,ray_norm,Complex.ofReal_re]
  refine (mul_le_of_le_one_left (exp_pos _).le (p.entry i i)).trans ?_
  exact exp_le_exp.mpr (by linarith only [high i k])

end Product
end HH
