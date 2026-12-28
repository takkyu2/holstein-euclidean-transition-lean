module

public import Holstein.ArcFactor

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def cover (z : ℝ) := 1000000000 * exp (-z/4000)

theorem slack (hz : 0 ≤ z) : exp (-z/2000)*(2*z^2+4*z+2) ≤ cover z := by
  have d : z+1 ≤ 8000*exp (z/8000) := by linarith [add_one_le_exp (z/8000)]
  have j := pow_le_pow_left₀ (by linarith only [hz]) d 2
  rw [mul_pow,← Real.exp_nat_mul] at j
  norm_num at j
  calc
    _ ≤ exp (-z/2000) * (1000000000 * exp (2*(z/8000))) := by
      gcongr
      linarith only [j, Real.exp_pos (2*(z/8000))]
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; unfold cover;ring_nf

theorem mask (hk : 0 ≤ k) (x t : ℝ) (ha : |a| ≤ 2*(k*t^2)^2+4*(k*t^2)+2) :
    |exp (-k*gap x t)*a| ≤ cover (k*t^2) := by
  rw [abs_mul,abs_of_pos (exp_pos _)]
  refine le_trans ?_ (slack (mul_nonneg hk (sq_nonneg t)))
  apply mul_le_mul _ ha (abs_nonneg _) (exp_pos _).le
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (gap_bound x t).1 hk]

theorem trig_bound (p : |a| ≤ 1) : |a/α| ≤ 1 := by
  rw [abs_div,abs_of_pos alpha,div_le_iff₀ alpha]
  unfold α;linarith

theorem factors (hk : 0 ≤ k) (x t : ℝ) :
    |pf k x t| ≤ k*t^2 ∧ |cf k x t| ≤ k*t^2 ∧ |rate (x+t)| ≤ 2 := by
  rw [pf,cf,abs_mul,abs_neg,abs_of_nonneg hk,abs_mul,abs_of_nonneg hk]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hk,mul_le_mul_of_nonneg_left ?_ hk,
    abs_le.mpr ⟨?_,(rate_bound _).2⟩⟩
  · linarith [prime_bound x t,sq_nonneg t]
  · linarith [excess_bound x t,sq_nonneg t]
  · linarith [(rate_bound (x+t)).1]

end Arc
end HH
