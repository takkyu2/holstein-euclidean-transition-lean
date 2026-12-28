module

public import Holstein.FarColor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Transport

open Matrix Heat Flow Word Macro


def drag (x y : ℝ) := (exp (-y) - exp (-x)) * (x-y)

theorem drag_flip (x y : ℝ) : drag x y = drag y x := by unfold drag;ring
theorem drag_nn (x y : ℝ) : 0 ≤ drag x y := by
  rcases le_total x y with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg h)))
      (sub_nonpos.mpr h)
  exact mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h))) (sub_nonneg.mpr h)

theorem drag_lower {d : ℝ} (hd : 0 ≤ d) :
    min 1 (d^2) ≤ 2 * ((1-exp (-d))*d) := by
  have a : 0 ≤ 1 - exp (-d) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have b : exp (-d) * (d+1) ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact add_one_le_exp _
  rcases le_total d 1 with h|h
  · have g : d ≤ 2 * (1 - exp (-d)) := by nlinarith [mul_nonneg a (sub_nonneg.mpr h)]
    exact (min_le_right ..).trans (by nlinarith)
  have g : 1 ≤ 2 * (1 - exp (-d)) := by nlinarith [exp_pos (-d)]
  exact (min_le_left ..).trans (by nlinarith)

theorem exp_jump {z : ℂ} (a : z.re = 1/2) {d : ℝ} (h : 0 ≤ d) :
    ‖Complex.exp (-z * d) - 1‖^2 ≤ 4 * (1 + ‖z‖^2) * min 1 (d^2) := by
  have u : ‖Complex.exp (-z * d) - 1‖ ≤ 2 := by
    apply (norm_sub_le ..).trans
    rw [ray_norm,a,norm_one]
    have q := exp_le_one_iff.mpr (by linarith : -(1:ℝ)/2*d ≤ 0)
    linarith
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · nlinarith [norm_nonneg (Complex.exp (-z*d) - 1),sq_nonneg ‖z‖]
  have v : ‖-z * d‖ = ‖z‖ * d := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  have p : ‖Complex.exp (-z * d) - 1‖ ≤ 2 * ‖-z * d‖ := by
    rcases le_total ‖-z * d‖ 1 with t|t
    · exact Complex.norm_exp_sub_one_le t
    · linarith
  apply (pow_le_pow_left₀ (norm_nonneg _) p 2).trans
  rw [v,mul_pow,mul_pow]
  nlinarith [sq_nonneg d]

theorem jump_order {z : ℂ} (a : z.re = 1/2) {x y : ℝ} (p : y ≤ x) :
    ‖Complex.exp (-z*x) - Complex.exp (-z*y)‖^2 ≤
      8 * (1 + ‖z‖^2) * drag x y := by
  have k : Complex.exp (-z*x) - Complex.exp (-z*y) =
      Complex.exp (-z*y) * (Complex.exp (-z*(x-y:ℝ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_sub];ring_nf
  have w : drag x y = exp (-y) * ((1-exp (-(x-y)))*(x-y)) := by
    rw [drag,← mul_assoc _ (1- _),mul_sub (exp (-y)) 1,mul_one,← Real.exp_add,
      show -y + -(x-y) = -x by ring]
  rw [k,norm_mul,mul_pow,ray_norm,a,sq,← Real.exp_add,
    show -(1/2:ℝ)*y + -(1/2:ℝ)*y = -y by ring,w]
  have u := exp_jump a (sub_nonneg.mpr p)
  have b := drag_lower (sub_nonneg.mpr p)
  calc
    _ ≤ exp (-y) * (4 * (1+‖z‖^2) * (2 * ((1-exp (-(x-y)))*(x-y)))) :=
      mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left b (by positivity))) (exp_pos _).le
    _ = _ := by ring

theorem jump_scalar {z : ℂ} (a : z.re = 1/2) (x y : ℝ) :
    ‖Complex.exp (-z*x) - Complex.exp (-z*y)‖^2 ≤
      8 * (1 + ‖z‖^2) * drag x y := by
  rcases le_total y x with p|p
  · exact jump_order a p
  rw [norm_sub_rev,drag_flip]
  exact jump_order a p

end Transport
end HH
