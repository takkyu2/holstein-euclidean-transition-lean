module

public import Holstein.KeelInterface

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {b : ℕ} {k c : ℝ}

theorem tinyExp {x : ℝ} (a : x ≤ -100000) : exp x ≤ 1/100000 := by
  rw [← neg_neg x,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (-x)])

theorem scarce (t : Rail.Cool b k) (w : 10000000*Trunk.rate b ≤ c) :
    k * (6*Tri.tolerance c) ≤ 1/1000 := by
  have v : k ≤ exp b := by
    refine t.hi.trans ?_
    rw [← mul_one (b:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) b
  unfold Tri.tolerance
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right v (exp_pos _).le) (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  rw [← exp_add]
  unfold Trunk.rate at w
  linarith only [tinyExp (show (b:ℝ)+ -(c/10/2) ≤ -100000 by
    linarith [Nat.cast_nonneg (α:=ℝ) b])]

def factorLoss (b : ℕ) (k c : ℝ) :=
  2*Crest.dust b + ENNReal.ofReal k * ENNReal.ofReal (6*Tri.tolerance c)

theorem loss_bound (t : Rail.Cool b k) (w : 10000000*Trunk.rate b ≤ c) :
    factorLoss b k c ≤ ENNReal.ofReal (1/100) := by
  have z := (exp_pos (-Trunk.rate b/4)).le
  have l := show 0 ≤ Tri.tolerance c from (exp_pos _).le
  unfold factorLoss Crest.dust Rail.pos
  rw [← ENNReal.ofReal_mul t.pos.le,← ENNReal.ofReal_ofNat (n:=4),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),← ENNReal.ofReal_ofNat (n:=2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by have := t.pos;positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [scarce t w,tinyExp (show -Trunk.rate b/4 ≤ -100000 by
    linarith only [Trunk.rate_min b])]

theorem blur_bound (t : Rail.Cool b k) :
    Rail.blur b k ≤ ENNReal.ofReal (1/10) := by
  have p := t.pos
  unfold Rail.blur Rail.pos
  rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have g : 3840/k ≤ 1/100 := (div_le_iff₀ p).mpr (by linarith only [t.lo,Trunk.rate_min b])
  exact ENNReal.ofReal_le_ofReal (by
    linarith only [g,tinyExp (show 7-Trunk.rate b ≤ -100000 by linarith only [Trunk.rate_min b])])

end Keel
end HH
