module

public import Holstein.ShadowRay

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

theorem shade_count (u : M.dirs = axes d L) (b : d ≤ 3) (i t : Z8.Box d L)
    (k : ℕ) : (((Web.touch (M.footprint t) i).filter fun E => E.card = k).card:ℝ) ≤ routes k := by
  have y : (Web.touch (M.footprint t) i).filter (fun E => E.card = k) ⊆ M.closeSets i i t k := by
    intro E p
    obtain ⟨v,rfl⟩ := mem_filter.mp p
    have g := Web.on_touch.mp v
    obtain ⟨⟨e,q⟩,w,r⟩ := (M.in_shade g).1
    have a : ∃ j ∈ M.origins i i t E.card, j ∈ E := by
      by_cases h : 2*E.card < L
      · exact M.traced g h
      exact ⟨e,by rw [origins,ite_eq_right h]; exact w q,q⟩
    obtain ⟨j,l,m⟩ := a
    exact mem_biUnion.mpr ⟨j,l,tour _ (M.raw_growth r w) m⟩
  unfold routes
  exact_mod_cast (card_le_card y).trans (M.close_bound u b i i t k)

theorem shade_cost (k : ℕ) :
    (9:ℝ)^k * exp (-(k:ℝ)*100000) * exp (100*(k:ℝ)) ≤
      (18:ℝ)^k * exp (-(k:ℝ)*12000) := by
  rw [mul_assoc,← exp_add]
  refine mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (exp_le_exp.mpr ?_)
    (exp_pos _).le (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) k]

end Wall.Model
end HH
