module

public import Holstein.WickCurve

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

variable {x y z t s h : ℝ}

theorem rounder_first (a : x ≤ 5) (b : y ≤ 5) :
    |rounder x - rounder y| ≤ 20*|x-y| := by
  have u (s : ℝ) (t : 0 ≤ s) : |hinge (x-s) - hinge (y-s)| ≤ 10*|x-y| := by
    simpa only [sub_sub_sub_cancel_right] using hinge_first
      (show x-s ≤ 5 by linarith) (show y-s ≤ 5 by linarith)
  rw [rounder,rounder,← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) bound).trans ?_
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (u (π/4) (by positivity)),abs_le.mp (u (3*π/4) (by positivity))]

theorem rounder_second (x h : ℝ) :
    |rounder (x+h)+rounder (x-h)-2*rounder x| ≤ 4*h^2 := by
  have u (s : ℝ) : |hinge (x+h-s) + hinge (x-h-s) - 2*hinge (x-s)| ≤ 2*h^2 := by
    rw [show x+h-s = x-s+h by ring,show x-h-s=x-s-h by ring]
    exact hinge_second ..
  rw [rounder,rounder,rounder,← mul_add,mul_left_comm 2,← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) bound).trans ?_
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (u (π/4)),abs_le.mp (u (3*π/4))]

theorem curve_first (a : |x| ≤ 5) (b : |y| ≤ 5) : |curve x - curve y| ≤ 41*|x-y| := by
  have u := rounder_first (abs_le.mp a).2 (abs_le.mp b).2
  have v := rounder_first (neg_le_abs x |>.trans a) (neg_le_abs y |>.trans b)
  rw [neg_sub_neg,abs_sub_comm y x] at v
  rw [curve,curve,abs_le]
  constructor <;> linarith only [abs_le.mp u,abs_le.mp v,le_abs_self (x-y),neg_le_abs (x-y)]

theorem curve_second (x h : ℝ) :
    |curve (x+h)+curve (x-h)-2*curve x| ≤ 8*h^2 := by
  have g := rounder_second (-x) (-h)
  rw [show -x + -h = -(x+h) by ring,show -x- -h = -(x-h) by ring,neg_sq] at g
  unfold curve
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp g,abs_le.mp (rounder_second x h)]

end Wick
end HH
