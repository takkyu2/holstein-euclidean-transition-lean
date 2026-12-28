module

public import Holstein.TrunkSum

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
variable {N N' : Finset (Sites d L) → Prop} {p q : List (Finset (Sites d L))}

def Tight (b : ℕ) (μ : Sites d L → ℕ) (N : Finset (Sites d L) → Prop) (X : Finset (Sites d L)) :=
  ∀ A ⊆ X, A.Nonempty → A ≠ X → N A →
    ∀ D, isolated X A D → D ≤ 4*outer (rank b μ A)

structure Ready (b : ℕ) (μ : Sites d L → ℕ) (N : Finset (Sites d L) → Prop)
    (X A : Finset (Sites d L)) : Prop where
  sub : A ⊆ X
  live : A.Nonempty
  good : N A
  small : 2*outer (rank b μ A)+1 < L
  gap : isolated X A (4*outer (rank b μ A)+1)

theorem proper_dist (h : A ⊆ X) (g : A.Nonempty) (e : A ≠ X) (t : isolated X A D) :
    D ≤ L := by
  obtain ⟨x,i⟩ := g
  obtain ⟨y,j,k⟩ := not_subset.mp (show ¬X ⊆ A from fun u => e (Subset.antisymm h u))
  exact (t _ i _ j k).trans (sep_bound _ _)

theorem force (h : A ⊆ X) (g : A.Nonempty) (e : A ≠ X) (a : N A)
    (t : isolated X A D) (w : 4*outer (rank b μ A) < D) :
    Ready b μ N X A := by
  have f := proper_dist h g e t
  have y : 1 ≤ outer (rank b μ A) := Nat.one_le_two_pow
  exact ⟨h,g,a,by omega,fun _ i _ j k => w.trans_le (t _ i _ j k)⟩

theorem inactive (t : ∀ A, ¬Ready b μ N X A) : Tight b μ N X :=
  fun _ h g e a _ i => le_of_not_gt fun w => t _ (force h g e a i w)

variable [NeZero L]

theorem Ready.later (t : Ready b μ N X A) (h : Ready b μ N (X \ A) B)
    (e : rank b μ B ≤ rank b μ A) : Ready b μ N X B := by
  refine ⟨h.sub.trans sdiff_subset,h.live,h.good,h.small,fun x i y j k => ?_⟩
  by_cases g : y ∈ A
  · have p := t.gap y g x (mem_sdiff.mp (h.sub i)).1 (mem_sdiff.mp (h.sub i)).2
    rw [Loop.reverse] at p
    have := outer_mono e
    omega
  exact h.gap x i y (mem_sdiff.mpr ⟨j,g⟩) k

end Trunk
end HH
