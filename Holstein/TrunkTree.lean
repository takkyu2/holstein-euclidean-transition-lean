module

public import Holstein.TrunkGlue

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
variable {p q : Finset (Finset (Sites d L))}

def isolated (X A : Finset (Sites d L)) (D : ℕ) :=
  ∀ x ∈ A, ∀ y ∈ X, y ∉ A → D ≤ sep x y

inductive Tree (X : Finset (Sites d L)) : Finset (Sites d L) → Prop
  | leaf {x : Sites d L} (i : x ∈ X) : Tree X {x}
  | fork {A B : Finset (Sites d L)} {x y : Sites d L}
      (left : Tree X A) (right : Tree X B) (dis : Disjoint A B)
      (i : x ∈ A) (j : y ∈ B) (a : isolated X A (sep x y))
      (b : isolated X B (sep x y)) : Tree X (A ∪ B)

theorem Tree.sub (t : Tree X A) : A ⊆ X := by
  induction t with
  | leaf i => exact singleton_subset_iff.mpr i
  | fork _ _ _ _ _ _ _ ih jh => exact union_subset ih jh

theorem Tree.live (t : Tree X A) : A.Nonempty := by
  cases t with
  | leaf => exact singleton_nonempty _
  | fork _ _ _ i => exact ⟨_,mem_union_left _ i⟩

structure Forest (X : Finset (Sites d L)) (p : Finset (Finset (Sites d L))) : Prop where
  trees : ∀ A ∈ p, Tree X A
  cover : ∀ x ∈ X, ∃ A ∈ p, x ∈ A
  apart : ∀ A ∈ p, ∀ B ∈ p, A ≠ B → Disjoint A B

theorem forest_init (X : Finset (Sites d L)) : Forest X (X.image fun x => {x}) := by
  refine ⟨?_,fun x h => ⟨{x},mem_image_of_mem _ h,mem_singleton_self _⟩,?_⟩
  · intro A a
    obtain ⟨x,h,rfl⟩ := mem_image.mp a
    exact Tree.leaf h
  intro A a B b e
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  obtain ⟨y,_,rfl⟩ := mem_image.mp b
  simpa using (show x≠y from fun t => e (by rw [t]))

end Trunk
end HH
