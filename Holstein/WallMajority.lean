module

public import Holstein.WallPrior

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}
variable [Fintype S] {δ K R η κ : ℝ} {r : Equiv.Perm S}
    {p : Dist (Z8.Box d L → S)} {P : (Z8.Box d L → S) → Prop}

theorem majority (u : M.dirs = axes d L) (m : 2 ≤ d) (b : d ≤ 3)
    (h : 12000 ≤ κ) (s : M.Sparse B κ p) (w : M.FixedEnds B P)
    (r : ∀ x, 0 < p.w x → P x) (ne : B.Nonempty) (l : exp (-(κ/2)) ≤ δ) :
    ∃ a : Z8.Box d L → Color, ∀ i, p.prob (fun x => M.col (x i) ≠ a i) ≤ δ := by
  obtain ⟨e,g⟩ := ne
  refine Classical.axiomOfChoice (r:=fun i (a : Color) => p.prob (fun x => M.col (x i) ≠ a) ≤ δ) ?_
  intro i
  refine p.prevalent (f:=fun x => M.col (x i)) ?_
  have y := M.rare_difference u m b h M.contrast (M.contrast_rare s w r) i e.1
  refine (Dist.prob_mono _ ?_).trans (y.trans l)
  intro x t v
  change 0 < p.w x.1 * p.w x.2 at t
  rw [M.fixed_zero w g x (r _ (pos_of_mul_pos_left t (p.nn _)))
    (r _ (pos_of_mul_pos_right t (p.nn _)))]
  exact sub_ne_zero.mpr (ink_inj.ne v)

end Wall.Model
end HH
