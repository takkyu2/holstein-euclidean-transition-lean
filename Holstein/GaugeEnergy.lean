module

public import Holstein.GaugeEdge
public import Holstein.GaugeIdentity

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {e : Edge X} {x y : Basis X K} {w : Edge X → ℝ} {t μ β : ℝ}


def cost (w : Edge X → ℝ) (p : Site X → ℝ) := ∑ e, w e * (slope p e)^2

theorem perturb (p : Site X → ℝ) (g : ∀ e, 0 ≤ w e)
    (h : ∀ e, w e ≠ 0 → |slope p e| ≤ 1) (v : Vec (Basis X K)) :
    ev v (dress (height p) (kinetic K w)) - ev v (kinetic K w) ≤
      cost w p * (16 * mass v) := by
  rw [kinetic,dress_sum,ev_sum,ev_sum,← Finset.sum_sub_distrib,cost,Finset.sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [dress_scale,ev_smul,ev_smul,slope_ev]
  by_cases a : w e = 0
  · simp [a]
  rw [← mul_sub,← sub_one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (((hop_bound K).JW' e).expect v))
      (sub_nonneg.mpr (one_le_cosh _))) (mul_le_mul_of_nonneg_right (cost_cosh (h e a))
        (mul_nonneg (by norm_num) (mass_nonneg v)))) (g e)

theorem perturbed_form (p : Site X → ℝ) (g : ∀ e, 0 ≤ w e)
    (h : ∀ e, w e ≠ 0 → |slope p e| ≤ 1) (t₀ : 0 ≤ t) (b : 0 ≤ β) (μ : ℝ)
    (v : Vec (Basis X K)) :
    ev v (dress (height p) ((-β) • HH.ham K w t μ)) ≤
      ev v ((-β) • HH.ham K w t μ) + (16*β*t*cost w p)*mass v := by
  simp only [HH.ham,dress_scale,dress_sub,dress_diag,ev_smul,ev_sub]
  linarith only [mul_le_mul_of_nonneg_left (perturb p g h v) (mul_nonneg b t₀)]

end Gauge
end HH
