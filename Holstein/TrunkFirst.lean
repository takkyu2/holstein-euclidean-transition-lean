module

public import Holstein.TrunkReady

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

structure First (b : ℕ) (μ : Sites d L → ℕ) (N : Finset (Sites d L) → Prop)
    (X A : Finset (Sites d L)) : Prop extends Ready b μ N X A where
  low : ∀ B, Ready b μ N X B → rank b μ A ≤ rank b μ B

theorem First.tight (t : First b μ N X A) : Tight b μ N A := by
  intro B h g e a D j
  by_contra! w
  have f := force h g e a j w
  have r := rank_sub b μ h
  have s : Ready b μ N X B := by
    refine ⟨f.sub.trans t.sub,g,a,f.small,fun x i y v z => ?_⟩
    by_cases u : y ∈ A
    · exact f.gap x i y u z
    have q := t.gap x (h i) y v u
    have := outer_mono r
    omega
  obtain ⟨x,i⟩ := g
  obtain ⟨y,v,z⟩ := not_subset.mp (show ¬A ⊆ B from fun p => e (Subset.antisymm h p))
  have q := ((rank_ok b μ A).1 _ (h i) _ v).trans ((dim_outer _).trans (outer_mono (t.low _ s)))
  have := j _ i _ v z
  omega

theorem first_exists (e : ∃ A, Ready b μ N X A) : ∃ A, First b μ N X A := by
  classical
  have p : ∃ n, ∃ A, Ready b μ N X A ∧ rank b μ A = n :=
    e.elim fun A h => ⟨_,A,h,rfl⟩
  obtain ⟨A,h,t⟩ := Nat.find_spec p
  exact ⟨A,h,fun B g => t.trans_le (Nat.find_min' p ⟨B,g,rfl⟩)⟩

def winner {ι : Type} (P : ι → Prop) (i : ι) :=
  ∃ h : ∃ j, P j, Classical.choose h = i

theorem winner.is {ι : Type} {P : ι → Prop} {i : ι} (e : winner P i) : P i := by
  obtain ⟨t,rfl⟩ := e
  exact Classical.choose_spec t

theorem winner.unique {ι : Type} {P : ι → Prop} {i j : ι}
    (h : winner P i) (g : winner P j) : i = j := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := g
  rfl

end Trunk
end HH
