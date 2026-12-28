module

public import Holstein.WebDraw
public import Holstein.JointLaw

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

variable {J Y : Type} [Fintype Y] {f : Y → Finset J} {q : X → Dist Y}
    {fee : J → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem merge_sparse (h : Sparse p live cost)
    (b : ∀ x, Sparse (q x) f fee) :
    Sparse (p.extend q) (fun x => (live x.1).disjSum (f x.2)) (Sum.elim cost fee) := by
  intro D
  have u (x : X × Y) (_ : 0 < (p.extend q).w x) (l : D ⊆ (live x.1).disjSum (f x.2)) :
      D.toLeft ⊆ live x.1 ∧ D.toRight ⊆ f x.2 :=
    ⟨fun _ w => inl_mem_disjSum.mp (l (mem_toLeft.mp w)),
      fun _ w => inr_mem_disjSum.mp (l (mem_toRight.mp w))⟩
  refine ((p.extend q).prob_mono u).trans ?_
  have n : 0 ≤ ∏ a ∈ D.toRight, fee a := by
    obtain ⟨x,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, p.w x ≠ 0 by simp [p.total])
    exact ((q x).prob_nn _).trans (b x _)
  refine ((p.extend_joint q (fun x => D.toLeft ⊆ live x) (fun y => D.toRight ⊆ f y)
    (fun x => b x _)).trans (mul_le_mul_of_nonneg_right (h _) n)).trans_eq ?_
  exact (prod_disjSum D.toLeft D.toRight (Sum.elim cost fee)).symm.trans
    (by rw [toLeft_disjSum_toRight])

end Wall.Web
end HH
