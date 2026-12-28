module

public import Holstein.WebBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Web

open Phase

open scoped Classical
variable {I V : Type} {R : I → Finset V} {A B C : Finset I} {i j k : V} {a : I}
variable {X : Type} [Fintype X] {p : Dist X} {live : X → Finset I} {cost : I → ℝ}
variable [Fintype I] [DecidableEq I]

def Load (R : I → Finset V) (cost : I → ℝ) (f : V → ℝ) :=
  ∀ i, (∑ a ∈ touch R i, ∑ k ∈ R a, cost a * exp (f i - f k)) ≤ 1

theorem sparse_walk (h : Sparse p live cost) (g : ∀ a, 0 ≤ cost a)
    {f : V → ℝ} (b : Load R cost f) (i j : V) (B : Finset I) :
    p.prob (liable R live j B i) ≤ (∏ a ∈ B, cost a) * exp (f j - f i) := by
  induction num : (univ \ B).card using Nat.strong_induction_on generalizing i B with
  | ind n ih =>
    by_cases e : i = j
    · subst j
      rw [sub_self,exp_zero,mul_one]
      exact (p.prob_mono (fun _ _ u => u.1)).trans (h B)
    let r := (∏ a ∈ B, cost a) * exp (f j - f i)
    have m : 0 ≤ r := mul_nonneg (prod_nonneg fun _ _ => g _) (exp_pos _).le
    have u := mul_le_mul_of_nonneg_left (b i) m
    rw [mul_one] at u
    refine (one_step p live R B e).trans (le_trans ?_ u)
    simp only [Finset.mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show touch R i \ B ⊆ touch R i from sdiff_subset)
      (fun a _ _ => sum_nonneg fun _ _ => mul_nonneg m (mul_nonneg (g a) (exp_pos _).le)))
    refine sum_le_sum fun a y => sum_le_sum fun k _ => ?_
    have t := (mem_sdiff.mp y).2
    have d : (univ \ insert a B).card < n := by
      rw [← num,show univ \ insert a B = (univ \ B).erase a by ext; simp]
      exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨mem_univ _,t⟩)
    refine (ih _ d k (insert a B) rfl).trans_eq ?_
    unfold r
    rw [prod_insert t,mul_mul_mul_comm,← exp_add]
    ring_nf

theorem reach_bound (h : Sparse p live cost) (g : ∀ a, 0 ≤ cost a)
    {f : V → ℝ} (b : Load R cost f) (i j : V) :
    p.prob (fun x => Reach R (live x) i j) ≤ exp (f j - f i) := by
  have y : liable R live j ∅ i = fun x => Reach R (live x) i j := by funext x; simp [liable]
  simpa [y] using sparse_walk h g b i j ∅

end Wall.Web
end HH
