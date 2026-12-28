module

public import Holstein.ComplexTime

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B M P Q : COp I} {z : ℂ} {u v : ℝ}

def Small (E : I → ℝ) (A : COp I) (m : ℝ) := 4 * exp (1+m) * gapForm E A ≤ traceZ E 1

omit [DecidableEq I] in
theorem traceZ_nn (E : I → ℝ) (b : ℝ) : 0 ≤ traceZ E b := sum_nonneg fun _ _ => (exp_pos _).le

omit [DecidableEq I] in
theorem small_norm {m : ℝ} (w : Small E A m) :
    4 * exp (1/2+m/2) * √(gapForm E A) ≤ 2 * √(traceZ E 1) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (gap_pos ..),sq_sqrt (traceZ_nn ..),
    sq (exp _),← Real.exp_add,show (1:ℝ)/2+m/2+(1/2+m/2)=1+m by ring]
  unfold Small at w
  linarith

theorem damped {m : ℝ} (w : Small E A m) (p : UnitBound P)
    (q : UnitBound Q) (h : z.re = 1/2) :
    ‖damp m z * relay E A P Q z‖ ≤ 2 * traceZ E 1 := by
  rw [norm_mul,damp_norm,h,relay]
  refine (mul_le_mul_of_nonneg_left (at_half E A h p q) (exp_pos _).le).trans ?_
  calc
    _ = (4 * exp (1/2+m/2) * √(gapForm E A)) * √(traceZ E 1) := by
      rw [show (1:ℝ)/2+m/2=2*(1/2:ℝ)^2+m*(1/2)-‖z‖^2+‖z‖^2 by ring,Real.exp_add]
      ring
    _ ≤ 2 * √(traceZ E 1) * √(traceZ E 1) :=
      mul_le_mul_of_nonneg_right (small_norm w) (sqrt_nonneg _)
    _ = _ := by rw [mul_assoc,← sq,sq_sqrt (traceZ_nn ..)]

theorem small_relay {m : ℝ} (hm : 0 ≤ m) (w : Small E A m) (a : UnitBound A)
    (p : UnitBound P) (q : UnitBound Q) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    ‖relay E A P Q u‖ ≤ exp (-(m*u)) * (2 * traceZ E 1) := by
  have l (z : ℂ) (h : z.re = 0) : ‖damp m z * relay E A P Q z‖ ≤ 2 * traceZ E 1 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (at_zero _ a p q h)
    rw [damp_norm,Real.exp_le_one_iff,h];nlinarith [sq_nonneg ‖z‖]
  have k := ((damp_strip m hm).mul (relay_strip E A P Q)).max hu hu' l
    (fun _ h => damped w p q h)
  rw [norm_mul,damp_norm,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs] at k
  rw [Real.exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by nlinarith : m*u ≤ 2*u^2+m*u-u^2)) (norm_nonneg _)).trans k

end Transport
end HH
