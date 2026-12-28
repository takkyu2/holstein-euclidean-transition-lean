module

public import Holstein.ArcMask

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem fac_bound (hk : 0 ≤ k) (x t : ℝ) : |fac k x t| ≤ cover (k*t^2) := by
  apply mask hk
  linarith only [(factors hk x t).2.2,sq_nonneg (k*t^2),mul_nonneg hk (sq_nonneg t)]

theorem fac₁_bound (hk : 0 ≤ k) (x t : ℝ) : |fac₁ k x t| ≤ cover (k*t^2) := by
  obtain ⟨u,_,w⟩ := factors hk x t
  apply mask hk
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have r := mul_le_mul u w (abs_nonneg _) (mul_nonneg hk (sq_nonneg t))
  linarith only [r,trig_bound (abs_sin_le_one (x+t)),sq_nonneg (k*t^2),mul_nonneg hk (sq_nonneg t)]

theorem fac₂_bound (hk : 0 ≤ k) (x t : ℝ) : |fac₂ k x t| ≤ cover (k*t^2) := by
  obtain ⟨u,v,w⟩ := factors hk x t
  have p := mul_nonneg hk (sq_nonneg t)
  apply mask hk
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (trig_bound (abs_cos_le_one _))).trans ?_)
  rw [abs_mul,abs_mul (2*_),abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have A : |pf k x t ^ 2 + cf k x t| ≤ (k*t^2)^2+k*t^2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ v)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) u _
  have a₁ := mul_le_mul A w (abs_nonneg _) (by positivity)
  have a₂ := mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
    (trig_bound (abs_sin_le_one (x+t))) (abs_nonneg _) (by positivity)
  linarith only [a₁,a₂]

theorem fac_floor (hk : 0 ≤ k) (x t : ℝ) :
    exp (-2*(k*t^2))*(1/2000) ≤ fac k x t := by
  refine mul_le_mul ?_ (rate_bound _).1 (by norm_num) (exp_pos _).le
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (gap_bound x t).2 hk]

end Arc
end HH
