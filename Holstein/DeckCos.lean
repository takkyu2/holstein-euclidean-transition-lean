module

public import Holstein.CoveReverse
public import Holstein.CoveGrid

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove

theorem pair_exp {a b c t : ℝ} (h : 0 ≤ t) (r : t ≤ 1) (s : 2*a ≤ b+c+t) :
    2 * pos a ≤ (1+ENNReal.ofReal t) * (pos b+pos c) := by
  have y : 2 ≤ (1+t)*(exp (b-a)+exp (c-a)) := by
    have p : 2-t ≤ exp (b-a)+exp (c-a) := by
      linarith only [s,add_one_le_exp (b-a),add_one_le_exp (c-a)]
    exact (show 2 ≤ (1+t)*(2-t) by nlinarith).trans (mul_le_mul_of_nonneg_left p (by positivity))
  rw [exp_sub,exp_sub,← add_div,← mul_div_assoc,le_div_iff₀ (exp_pos a)] at y
  simpa only [Rail.pos,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1+t),ENNReal.ofReal_add zero_le_one h,
    ENNReal.ofReal_add (exp_pos b).le (exp_pos c).le,ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal y

theorem pair_cost (x y : ℝ) :
    Arc.cost (x+y)+Arc.cost (x-y) ≤ 2*Arc.cost x + y^2 := by
  unfold Arc.cost
  rw [Real.cos_add,Real.cos_sub]
  linarith only [defect_sq y,mul_nonneg (sub_nonneg.mpr (cos_le_one x))
    (sub_nonneg.mpr (cos_le_one y))]

end Deck
end HH
