module

public import Holstein.ShadowCatalogue

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}
open Web
variable {t r : Z8.Box d L} {z : Z8.Box d L → ℝ}

theorem shade_margin (u : M.dirs = axes d L) (b : d ≤ 3) (t : Z8.Box d L) :
    Web.Margin (M.footprint t) fee rate := by
  intro i
  have eq (E) (h : E ∈ Web.touch (M.footprint t) i) : E.card ∈ Icc 1 M.links.card := by
    obtain ⟨q,l,_⟩ := (M.in_shade (Web.on_touch.mp h)).1
    exact mem_Icc.mpr ⟨card_pos.mpr q,card_le_card l⟩
  have m := mul_le_mul_of_nonneg_left (half_sum M.links.card) (exp_pos (-(12000/2))).le
  rw [mul_one,mul_sum] at m
  have v : exp (-(12000/2)) ≤ 1/2000 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (12000/2:ℝ)])
  refine le_trans ?_ (m.trans v)
  rw [← sum_fiberwise_of_maps_to eq]
  refine sum_le_sum fun k h => ?_
  refine le_trans ?_ (route_pay (mem_Icc.mp h).1 (le_refl _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (M.shade_count u b i t k) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun E g => ?_
  rw [← (mem_filter.mp g).2]
  exact shade_cost _

end Wall.Model
end HH
