module

public import Holstein.WallDouble
public import Holstein.FaceEstimate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}
variable [Fintype S] {δ K R η κ : ℝ} {r : Equiv.Perm S} {p : Dist (V → S)} {P : (V → S) → Prop}

theorem contrast_rare (s : M.Sparse B κ p) (w : M.FixedEnds B P)
    (r : ∀ x, 0 < p.w x → P x) (E : Finset (V × V)) :
    (p.twin p).prob (fun x => E ⊆ M.bad (M.contrast x)) ≤
      18^E.card * exp (-(E.card:ℝ)*κ) := by
  by_cases g : Disjoint E B
  · exact (Dist.prob_mono _ (fun x _ v => v.trans (M.contrast_cover x))).trans
      (M.pair_union s g)
  refine Dist.bound _ fun x a => ?_
  have z : ¬ E ⊆ M.bad (M.contrast x) := by
    change 0 < p.w x.1 * p.w x.2 at a
    have h := pos_of_mul_pos_left a (p.nn _)
    have b := pos_of_mul_pos_right a (p.nn _)
    exact fun l => g (Disjoint.mono_left l (M.contrast_off w x (r _ h) (r _ b)))
  rw [ite_eq_right z]
  positivity

omit [DecidableEq V] [Fintype S] in
theorem fixed_zero (w : M.FixedEnds B P) (g : e ∈ B) (x : (V → S) × (V → S))
    (a : P x.1) (b : P x.2) : M.contrast x e.1 = 0 := by
  simp [contrast,dye,(w.2 _ _ a b _ g).1]

theorem one_more (s : M.Sparse B κ p) (h : 12000 ≤ κ)
    (z : e ∈ M.links) (v : e ∉ B) :
    p.prob (fun x => M.col (x e.1) ≠ M.col (x (dst e))) ≤ 1/4 := by
  have l := s {e} (by simpa using v)
  refine (p.prob_mono (Q:=fun x => {e} ⊆ M.flaws x)
    (fun _ _ w => singleton_subset_iff.mpr (M.in_flaws.mpr ⟨z,w⟩))).trans (l.trans ?_)
  rw [card_singleton,pow_one,Nat.cast_one,neg_one_mul,exp_neg,← div_eq_mul_inv]
  rw [div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp κ]

end Wall.Model
end HH
