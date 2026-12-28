module

public import Holstein.WebMoment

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

theorem tilted (h : Sparse p live cost) (g : ∀ a, 0 ≤ cost a)
    (weight : I → ℝ) (q : ∀ a, 0 ≤ weight a) :
    p.avg (fun x => exp (∑ a ∈ live x, weight a)) ≤
      exp (∑ a, cost a * (weight a * exp (weight a))) := by
  let b := fun a => exp (weight a) - 1
  have n (a) : 0 ≤ b a := sub_nonneg.mpr (one_le_exp_iff.mpr (q a))
  have w (x) : exp (∑ a ∈ live x, weight a) = ∏ a, (1 + raised live b x a) := by
    rw [Real.exp_sum,← prod_subset (subset_univ (live x)) (f:=fun a => 1+raised live b x a)
      (fun a _ t => by simp [raised,t])]
    exact prod_congr rfl fun a t => by simp [raised,t,b]
  simp_rw [w]
  refine (moment h g b n).trans (exp_le_exp.mpr (sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left ?_ (g a)))
  have r := mul_le_mul_of_nonneg_left (add_one_le_exp (-weight a)) (exp_pos (weight a)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at r
  unfold b
  linarith only [r]

theorem upper_tail (h : Sparse p live cost) (g : ∀ a, 0 ≤ cost a)
    (weight : I → ℝ) (q : ∀ a, 0 ≤ weight a) (m : ℝ) :
    p.prob (fun x => m ≤ ∑ a ∈ live x, weight a) ≤
      exp ((∑ a, cost a * (weight a * exp (weight a))) - m) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm,Dist.prob,← Dist.scale]
  refine le_trans ?_ (tilted h g weight q)
  apply p.le
  intro x _
  split
  · next l => rw [mul_one];exact exp_le_exp.mpr l
  · rw [mul_zero];exact (exp_pos _).le

end Wall.Web
end HH
