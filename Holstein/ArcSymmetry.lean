module

public import Holstein.ArcSubst

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem correct_even (τ x : ℝ) : correct τ (-x) = correct τ x := by
  unfold correct total
  rw [flip_mass (amp τ (-x))]
  congr 2
  ext y
  unfold amp fac gap excess rate cost
  rw [neg_div,← neg_add,cos_neg,cos_neg,sin_neg,neg_mul_neg,neg_sq]

theorem correct_period (τ x : ℝ) : correct τ (x+2*π) = correct τ x := by
  unfold correct total
  congr 2
  ext y
  simp [amp,fac,gap,excess,cost,rate,add_right_comm x (2*π)]

theorem untilt_neg (x : ℝ) : untilt (-x) = -untilt x := by
  apply tilt_inc.injective
  rw [right]
  nth_rw 1 [← right x]
  simp [tilt];ring

theorem G_even (x : ℝ) : G (-x) = G x := by simp [G,untilt_neg,rest,cost]

theorem untilt_period (x : ℝ) : untilt (x+2*π) = untilt x+2*π := by
  apply tilt_inc.injective
  rw [right]
  nth_rw 1 [← right x]
  unfold tilt; rw [sin_add_two_pi];ring

theorem G_period (x : ℝ) : G (x+2*π) = G x := by simp [G,untilt_period,rest,cost]

theorem G_nonneg (x : ℝ) : 0 ≤ G x := by
  refine le_trans ?_ (rest_floor _)
  exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by norm_num)

end Arc
end HH
