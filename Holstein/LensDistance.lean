module

public import Holstein.LensWindow
public import Holstein.PlaneCensus

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro Phase Port Relay Sew Period Shard Wall Tri Gas Web
open Z8 Wall.Model
variable {d N L m : ℕ} [NeZero L] [NeZero m] {ρ₀ : Option Bool} {a : Bool}
    {c t β μ k u v : ℝ} {D : Junction}
    {M : Op (Site (Index d m L))}

theorem fall_behind (A : ℝ) {B : ℝ} (h : 0 < B) :
    ∀ᶠ r : ℕ in atTop, A * exp (-(r:ℝ)/4) ≤ B * Drum.depth r := by
  have g := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const (by norm_num : (0:ℝ) < 8))
  filter_upwards [g.eventually (eventually_ge_atTop (A*8/B))] with r e
  have u : A*8 ≤ B * exp (r/8) := (div_le_iff₀ h).mp e |>.trans_eq (mul_comm _ _)
  have v : (r:ℝ)+1 ≤ 8 * exp (r/8) := by linarith [Real.add_one_le_exp ((r:ℝ)/8)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Drum.depth_big r) h.le)
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,mul_one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
  by_cases s : 0 ≤ A
  · refine (mul_le_mul_of_nonneg_left v s).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add,show (r:ℝ)/8+r/8 = r/4 by ring]
  exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp s).le (by positivity)).trans (by positivity)

theorem close_to_cell {i j : Sites d L} (s : 3 ≤ L) (b : 1 ≤ β)
    (z : ResolvesPair d m L t β μ M) (g : tight true t i j M)
    (x y : Site (Fin m)) :
    pairing m t β μ i j ≤ M (leg i x) (leg j y) + pref m t * exp (-(sep i j:ℝ)/4) := by
  rw [cell_value s b z,uniformCell]
  refine (avg_le fun l => ?_).trans_eq (avg_const _)
  refine (avg_le fun r => ?_).trans_eq (avg_const _)
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (g l r x y))

end Lens
end HH
