module

public import Holstein.TrunkForest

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

def Neighbor (p : Finset (Finset (Sites d L))) (D : ℕ) :=
  ∃ A ∈ p, ∃ B ∈ p, A ≠ B ∧ ∃ x ∈ A, ∃ y ∈ B, sep x y = D

theorem Forest.neighbor (h : Forest X p) (u : X.Nonempty) (e : ¬Tree X X) :
    ∃ D, Neighbor p D := by
  obtain ⟨x,g⟩ := u
  obtain ⟨A,a,i⟩ := h.cover x g
  have t : ¬X ⊆ A := fun j => e ((Subset.antisymm (h.trees A a).sub j) ▸ h.trees A a)
  obtain ⟨y,w,k⟩ := not_subset.mp t
  obtain ⟨B,b,j⟩ := h.cover y w
  exact ⟨_,A,a,B,b,fun p => k (p.symm ▸ j),x,i,y,j,rfl⟩

open scoped Classical in
theorem Forest.isolate (h : Forest X p) (u : ∃ r, Neighbor p r) (a : A ∈ p) :
    isolated X A (Nat.find u) := by
  intro x i y g k
  obtain ⟨B,b,j⟩ := h.cover y g
  exact Nat.find_min' u ⟨A,a,B,b,fun t => k (t.symm ▸ j),x,i,y,j,rfl⟩

theorem build (u : X.Nonempty) : Tree X X := by
  classical
  by_contra y
  have w : ∃ n, ∃ p, Forest X p ∧ p.card = n := ⟨_,_,forest_init X,rfl⟩
  obtain ⟨p,h,o⟩ := Nat.find_spec w
  have t := h.neighbor u y
  obtain ⟨A,a,B,b,e,x,i,z,j,k⟩ := Nat.find_spec t
  have r : Tree X (A ∪ B) := Tree.fork (h.trees _ a) (h.trees _ b) (h.apart _ a _ b e)
    i j (by rw [k];exact h.isolate t a) (by rw [k];exact h.isolate t b)
  have m := Nat.find_min' w ⟨_,h.fuse_ok a b r,rfl⟩
  rw [← o] at m
  exact (fuse_lt a b e).not_ge m

end Trunk
end HH
