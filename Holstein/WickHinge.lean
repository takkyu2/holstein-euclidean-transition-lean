module

public import Holstein.SprigWheel

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

variable {x y z t s h : ℝ}

def hinge (x : ℝ) := (max x 0)^2

theorem hinge_flat (b : x ≤ 0) : hinge x = 0 := by simp [hinge,max_eq_right b]

theorem hinge_rise (b : 0 ≤ x) : hinge x = x^2 := by rw [hinge,max_eq_left b]

theorem hinge_tangent (x h : ℝ) :
    0 ≤ hinge (x+h) - hinge x - 2*(max x 0)*h ∧
    hinge (x+h) - hinge x - 2*(max x 0)*h ≤ h^2 := by
  rcases le_total 0 x with a|a <;> rcases le_total 0 (x+h) with b|b
  · rw [hinge_rise a,hinge_rise b,max_eq_left a]
    constructor <;> nlinarith only [sq_nonneg h]
  · rw [hinge_rise a,hinge_flat b,max_eq_left a]
    constructor <;> nlinarith only [mul_nonpos_of_nonneg_of_nonpos a b,sq_nonneg (x+h),sq_nonneg x]
  · rw [hinge_flat a,hinge_rise b,max_eq_right a]
    constructor <;> nlinarith only [mul_nonpos_of_nonpos_of_nonneg a b,sq_nonneg (x+h),sq_nonneg x]
  rw [hinge_flat a,hinge_flat b,max_eq_right a]
  simp [sq_nonneg]

theorem hinge_second (x h : ℝ) :
    |hinge (x+h)+hinge (x-h)-2*hinge x| ≤ 2*h^2 := by
  rw [abs_le,sub_eq_add_neg x h]
  constructor <;> linarith only [hinge_tangent x h,hinge_tangent x (-h),sq_nonneg h]

theorem hinge_first (a : x ≤ 5) (b : y ≤ 5) : |hinge x - hinge y| ≤ 10*|x-y| := by
  have v : |max x 0 - max y 0| ≤ |x-y| := by
    have d := le_abs_self (x-y)
    have e := neg_le_abs (x-y)
    have f := abs_nonneg (x-y)
    rw [abs_le];rcases max_choice x 0 with u|u <;> rcases max_choice y 0 with v|v <;>
      rw [u,v] <;> have l := le_max_left x 0 <;> have m := le_max_left y 0 <;>
      have t := le_max_right x 0 <;> have w := le_max_right y 0 <;> constructor <;> linarith
  rw [hinge,hinge,sq_sub_sq,abs_mul]
  exact mul_le_mul (abs_le.mpr ⟨by linarith [le_max_right x 0,le_max_right y 0],
    by linarith [max_le a (by norm_num : (0:ℝ) ≤ 5),max_le b (by norm_num : (0:ℝ) ≤ 5)]⟩) v (abs_nonneg _) (by norm_num)

end Wick
end HH
