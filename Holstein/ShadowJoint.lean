module

public import Holstein.Shadow
public import Holstein.WallFreeze

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}

variable [Fintype S] {p : Dist (V → S)} {κ : ℝ}

theorem plate_bound (h : M.Sparse ∅ κ p) (b : 100000 ≤ κ)
    (z : (V → S) → V → ℝ) (g : ∀ x, M.bad (z x) ⊆ M.flaws x) :
    Web.Sparse p (fun x => M.plates (z x)) fee := by
  intro D
  by_cases y : ∃ x, D ⊆ M.plates (z x)
  · obtain ⟨x,q⟩ := y
    have r : (D.biUnion id).card = ∑ E ∈ D, E.card :=
      card_biUnion (fun _ v _ t e => M.separated (q v) (q t) e)
    have u (s : V → S) (_ : 0 < p.w s) (l : D ⊆ M.plates (z s)) :
        D.biUnion id ⊆ M.flaws s := by
      intro e w
      obtain ⟨E,a,k⟩ := mem_biUnion.mp w
      exact g s ((M.plate_properties (l a)).2 k)
    refine ((p.prob_mono u).trans (h _ (disjoint_empty_right ..))).trans ?_
    simp only [fee,prod_mul_distrib,← prod_pow_eq_pow_sum,← Real.exp_sum,← sum_mul,
      sum_neg_distrib,← Nat.cast_sum,r]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left b
      (neg_nonpos.mpr (Nat.cast_nonneg _)))) (by positivity)
  refine le_trans ?_ (prod_nonneg (s:=D) fun _ _ => fee_nn _)
  exact p.bound fun x _ => ite_eq_right (fun l => y ⟨x,l⟩) |>.le

end Wall.Model
end HH
