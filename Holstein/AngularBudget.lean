module

public import Holstein.ArcPressure

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)


theorem tail_charge (p : Meeting c H x y s) (hc : 1000000 ≤ c)
    (h : v ∈ zone (32*c)) :
    (|v|+2*stiffness c s)*(6*tolerance c) ≤ 400000 := by
  have a : |v| ≤ 3300*c := by
    have q := abs_le.mpr h
    unfold rangeField at q
    linarith only [q,hc]
  have j : stiffness c s ≤ 2*c := by
    rw [stiffness]
    linarith only [mul_le_mul_of_nonneg_left (intervals p).2 p.cpos.le]
  have g : c * tolerance c ≤ 20 := by
    rw [tolerance,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (c/10/2)]
  have t : 0 < tolerance c := exp_pos _
  linarith only [g,mul_le_mul_of_nonneg_right (add_le_add a
    (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2))) t.le]

def Adequate (b : ℕ) (η c : ℝ) :=
  1000000 ≤ c ∧ log (6*(b:ℝ))+400002 ≤ (c/5) * (η/2)

theorem achieve {η : ℝ} (e : 0 < η) :
    ∃ b : ℕ, 0 < b ∧ Tight b (η/6) ∧ ∀ᶠ c in atTop, Adequate b η c := by
  obtain ⟨b,q,k⟩ := narrow (show 0 < η/6 by positivity)
  refine ⟨b,q,k,?_⟩
  filter_upwards [eventually_ge_atTop 1000000,
    eventually_ge_atTop ((log (6*(b:ℝ))+400002)*10/η)] with c h y
  exact ⟨h,by linarith only [(div_le_iff₀ e).mp y]⟩

end Tri
end HH
