module

public import Holstein.TrunkTour
public import Holstein.TrunkBuild

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L]

theorem Tree.tour (h : Tree X A) (g : Fuel b μ X w) :
    ∃ x n p, Walk x x A n p ∧ n + 2 = 2*A.card ∧
      ((4*rank b μ A+p+272:ℕ) : ℝ) ≤ labor b μ A + ∑ z ∈ area X A, w z := by
  induction h with
  | @leaf x i =>
    refine ⟨x,0,0,Walk.stand,by simp,?_⟩
    rw [Nat.add_zero]
    exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (labor_leaf _ _ _))
      (sum_nonneg fun _ _ => g.nn _)
  | @fork A B x y t u e i j a c ih jh =>
    obtain ⟨_,n,p,l,h,k⟩ := ih
    obtain ⟨_,m,q,r,f,v⟩ := jh
    refine ⟨_,_,_,(l.rotate i).join (r.rotate j),?_,?_⟩
    · rw [card_union_of_disjoint e];omega
    have w := g.fork t u e i j a c
    have y' := (Nat.cast_le (α:=ℝ)).mpr (fork_price b μ e i j)
    rw [labor_add _ _ e]
    push_cast at k v y' ⊢
    linarith only [k,v,w,y']

theorem Fuel.walk (g : Fuel b μ X w) (h : x ∈ X) :
    ∃ n p, Walk x x X n p ∧ n+2=2*X.card ∧
      ((4*rank b μ X+p:ℕ) : ℝ) ≤ labor b μ X + ∑ z, w z := by
  obtain ⟨_,n,p,t,a,c⟩ := (build ⟨x,h⟩).tour g
  exact ⟨n,p,t.rotate h,a,le_trans (Nat.cast_le.mpr (Nat.le_add_right _ 272))
    (c.trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => g.nn _)) _))⟩

end Trunk
end HH
