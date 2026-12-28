module

public import Holstein.MeltHole
public import Holstein.MeltBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {τ k x y z : ℝ}

theorem empty_lower (h : 2 ≤ k) :
    1 ≤ k * √(π/(k/2)) := by
  have t : 0 < k := by linarith
  rw [← div_le_iff₀' t]
  apply Real.le_sqrt_of_sq_le
  field_simp
  nlinarith [Arc.circle_size]

theorem fixed_cost {b : ℕ} (h : 2*π ≤ Arc.strength τ) (g : Arc.strength τ ≤ unit b) (x : ℝ) :
    mixed τ fixed x ≤ Rail.pos (3+2*b) * emptyMass τ := by
  have u : 2 ≤ Arc.strength τ := by linarith [Arc.circle_size]
  have a : ENNReal.ofReal (unit b) ≤ Rail.pos (b:ℝ) := by
    unfold Rail.pos unit
    rw [show (b:ℝ) = (b:ℝ)*1 by ring,Real.exp_nat_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num)
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) _)
  have w : 1 ≤ Rail.pos (b:ℝ) * ENNReal.ofReal (√(π/(Arc.strength τ/2))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((ENNReal.ofReal_le_ofReal g).trans a) bot_le)
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.one_le_ofReal.mpr (empty_lower u)
  have r := (ENNReal.ofReal_le_ofReal (h.trans g)).trans a
  refine (fixed_bound u x).trans ?_
  have e := mul_le_mul' r w
  rw [mul_one] at e
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (bot_le : (0:ℝ≥0∞) ≤ Rail.pos 3))
    (bot_le : (0:ℝ≥0∞) ≤ 2)).trans_eq ?_
  rw [emptyMass,two_mul (b:ℝ),pos_add,pos_add]
  ac_rfl

end Melt
end HH
