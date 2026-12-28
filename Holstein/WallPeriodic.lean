module

public import Holstein.WallLedger
public import Holstein.WallMajority
public import Holstein.WallMajorEdges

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

/-- Arbitrary prescribed disagreeing colors on a specified edge set cost
at least the residual surface rate, also away from equal prices. -/
theorem periodic_credit (u : M.dirs = axes d L) (m : 2 ≤ d) (b : d ≤ 3)
    (g : Function.Surjective M.col) (c : M.Control K R η r) (w : M.Strong K R δ η κ)
    (h : 12000 ≤ κ) (l : exp (-(κ/2)) ≤ δ) (v : δ ≤ 1/4)
    (B : Finset (Z8.Box d L × Z8.Box d L)) : M.Credit κ B := by
  induction n : M.links.card - B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    intro P f
    by_contra! z
    have t : ∃ x, P x := by
      by_contra e
      rw [normZ_zero _ e] at z
      exact z.not_ge (mul_nonneg (normZ_nn ..) (exp_pos _).le)
    have q := M.surplus f t z (fun A a r =>
      ih _ (by have := card_le_card a; omega) A rfl)
    have e := fun x => (supported (M.energy univ) t x).mp
    obtain ⟨a,j⟩ := M.majority u m b h q f e (M.positive_size z) l
    obtain ⟨y,k,d,o,i⟩ := M.patch_colors q f e t h v a j
    apply z.not_ge
    have x := M.meets_payment c w ((exp_pos _).le.trans l) y k t o i g
    rwa [d] at x

theorem periodic_sparse (u : M.dirs = axes d L) (m : 2 ≤ d) (b : d ≤ 3)
    (g : Function.Surjective M.col) (c : M.Control K R η r) (w : M.Strong K R δ η κ)
    (h : 12000 ≤ κ) (l : exp (-(κ/2)) ≤ δ) (v : δ ≤ 1/4)
    (t : ∃ _ : Z8.Box d L → S, True) :
    M.Sparse ∅ κ (boltz (M.energy univ) (fun _ => True) t) := by
  refine M.sparse_of_records ?_
  intro E _ _ a
  rw [shares,div_le_iff₀ (normZ_pos _ t),mul_comm]
  have q : M.FixedEnds ∅ (fun _ => True) := ⟨by simp,by simp⟩
  simpa using M.periodic_credit u m b g c w h l v _ _ (M.fix_more a q)

theorem periodic_agree (u : M.dirs = axes d L) (m : 2 ≤ d) (b : d ≤ 3)
    (g : Function.Surjective M.col) (c : M.Control K R η r) (w : M.Strong K R δ η κ)
    (h : 12000 ≤ κ) (l : exp (-(κ/2)) ≤ δ) (v : δ ≤ 1/4)
    (t : ∃ _ : Z8.Box d L → S, True) (i j : Z8.Box d L) :
    (boltz (M.energy univ) (fun _ => True) t).prob
      (fun x => M.col (x i) ≠ M.col (x j)) ≤ exp (-(κ/2)) := by
  have y := M.periodic_sparse u m b g c w h l v t
  refine (Dist.prob_mono _ (Q:=fun x => M.dye x i ≠ M.dye x j)
    (fun _ _ l => ink_inj.ne l)).trans (M.rare_difference u m b h M.dye ?_ i j)
  intro H
  exact (y H (by simp)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) H.card)
      (exp_pos _).le)

end Wall.Model
end HH
