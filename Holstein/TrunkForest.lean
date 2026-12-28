module

public import Holstein.TrunkTree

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

def fuse (p : Finset (Finset (Sites d L))) (A B : Finset (Sites d L)) :=
  insert (A ∪ B) ((p.erase A).erase B)

theorem fuse_lt (a : A ∈ p) (b : B ∈ p) (e : A ≠ B) : (fuse p A B).card < p.card := by
  have u : B ∈ p.erase A := mem_erase.mpr ⟨e.symm,b⟩
  have h := card_insert_le (A ∪ B) ((p.erase A).erase B)
  rw [card_erase_of_mem u,card_erase_of_mem a] at h
  have y := card_pos.mpr (show (p.erase A).Nonempty from ⟨_,u⟩)
  rw [card_erase_of_mem a] at y
  unfold fuse;omega

theorem Forest.fuse_ok (h : Forest X p) (a : A ∈ p) (b : B ∈ p) (t : Tree X (A ∪ B)) :
    Forest X (fuse p A B) := by
  have u (C : Finset (Sites d L)) (v : C ∈ (p.erase A).erase B) :
      C ∈ p ∧ Disjoint C (A ∪ B) := by
    obtain ⟨w,y⟩ := mem_erase.mp v
    obtain ⟨e,o⟩ := mem_erase.mp y
    exact ⟨o,disjoint_union_right.mpr ⟨h.apart C o A a e,h.apart C o B b w⟩⟩
  constructor
  · intro C c
    rcases mem_insert.mp c with rfl|v
    · exact t
    exact h.trees _ (u _ v).1
  · intro x g
    obtain ⟨C,c,i⟩ := h.cover x g
    by_cases y : C=A
    · subst C;exact ⟨_,mem_insert_self _ _,mem_union_left _ i⟩
    by_cases r : C=B
    · subst C;exact ⟨_,mem_insert_self _ _,mem_union_right _ i⟩
    exact ⟨C,mem_insert_of_mem (mem_erase.mpr ⟨r,mem_erase.mpr ⟨y,c⟩⟩),i⟩
  intro C c D d j
  rcases mem_insert.mp c with rfl|v <;> rcases mem_insert.mp d with rfl|w
  · exact (j rfl).elim
  · exact (u _ w).2.symm
  · exact (u _ v).2
  exact h.apart _ (u _ v).1 _ (u _ w).1 j

end Trunk
end HH
