module

public import Holstein.HeatSlope

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B M P Q : COp I} {z : ℂ} {u v : ℝ}

def gapForm (E : I → ℝ) (A : COp I) := ∑ i, ∑ j, drag (E i) (E j) * ‖A i j‖^2
def flux (E : I → ℝ) (A : COp I) (z : ℂ) := ray E z * A - A * ray E z

omit [DecidableEq I] in
theorem gap_pos (E : I → ℝ) (A : COp I) : 0 ≤ gapForm E A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (drag_nn ..) (sq_nonneg _)

theorem hs_heat (E : I → ℝ) (a : z.re = 1/2) :
    hsn (ray E z) = √(traceZ E 1) := by
  unfold hsn
  congr 1
  rw [hs2_rows,traceZ]
  refine sum_congr rfl fun i _ => ?_
  rw [squares,sum_eq_single i]
  · rw [ray,diagonal_apply_eq,ray_norm,a,sq,← exp_add];congr 1;ring
  · intro j _ h; simp [ray,h.symm]
  · simp

theorem flux_hs_sq (E : I → ℝ) (A : COp I) (a : z.re = 1/2) :
    hs2 (flux E A z) ≤ 8 * (1 + ‖z‖^2) * gapForm E A := by
  rw [hs2_rows,gapForm,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [squares,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [flux,Matrix.sub_apply,ray,diagonal_mul,mul_diagonal,mul_comm (A i j),← sub_mul,
    norm_mul,mul_pow,← mul_assoc _ (drag _ _)]
  exact mul_le_mul_of_nonneg_right (jump_scalar a _ _) (sq_nonneg _)

theorem flux_hs (E : I → ℝ) (A : COp I) (a : z.re = 1/2) :
    hsn (flux E A z) ≤ 4 * exp (‖z‖^2) * √(gapForm E A) := by
  have h := gap_pos E A
  have p : 8 * (1+‖z‖^2) ≤ (4 * exp (‖z‖^2))^2 := by
    have k := add_one_le_exp (‖z‖^2)
    nlinarith [sq_nonneg ‖z‖,sq_nonneg (exp (‖z‖^2)-1)]
  rw [hsn,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt h]
  exact (flux_hs_sq _ _ a).trans (mul_le_mul_of_nonneg_right p h)

theorem at_half (E : I → ℝ) (A : COp I) (a : z.re = 1/2)
    (p : UnitBound P) (q : UnitBound Q) :
    ‖trace (flux E A z * P * ray E (1-z) * Q)‖ ≤
      4 * exp (‖z‖^2) * √(gapForm E A) * √(traceZ E 1) := by
  rw [Matrix.mul_assoc (flux E A z) P]
  have b : (1-z).re = 1/2 := by simp only [Complex.sub_re,Complex.one_re,a];ring
  have g := hs_dual (flux E A z) (P * ray E (1-z)) Q 1 q.op
  rw [mul_one] at g
  have h := hs_product p.op (ray E (1-z))
  rw [one_mul,hs_heat E b] at h
  exact g.trans (mul_le_mul (flux_hs _ _ a) h (sqrt_nonneg _) (by positivity))

end Transport
end HH
