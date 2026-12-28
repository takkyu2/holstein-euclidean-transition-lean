module

public import Holstein.TrunkBalance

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
variable {v : Sites d L} {p q a c : ℕ}

inductive Walk (x : Sites d L) : Sites d L → Finset (Sites d L) → ℕ → ℕ → Prop
  | stand : Walk x x {x} 0 0
  | step {y z : Sites d L} {A : Finset (Sites d L)} {n p r : ℕ} (w : Walk x y A n p) (e : jump (sep y z) ≤ r) :
      Walk x z (insert z A) (n+1) (p+r)

theorem Walk.start (g : Walk x y A n p) : x ∈ A := by
  induction g with
  | stand => exact mem_singleton_self _
  | step _ _ ih => exact mem_insert_of_mem ih

theorem Walk.last (g : Walk x y A n p) : y ∈ A := by
  cases g with
  | stand => exact mem_singleton_self _
  | step => exact mem_insert_self _ _

theorem Walk.append (g : Walk x y A n p) (h : Walk y z B m q) :
    Walk x z (A ∪ B) (n+m) (p+q) := by
  induction h with
  | stand => rw [union_eq_left.mpr (singleton_subset_iff.mpr g.last),add_zero,add_zero];exact g
  | step _ e ih =>
    rw [union_insert,← add_assoc,← add_assoc]
    exact ih.step e

theorem Walk.split (g : Walk x y A n p) (u : z ∈ A) :
    ∃ B C m r q s, Walk x z B m q ∧ Walk z y C r s ∧
      A = B ∪ C ∧ n = m+r ∧ p = q+s := by
  induction g with
  | stand =>
    obtain rfl := mem_singleton.mp u
    exact ⟨_,_,_,_,_,_,stand,stand,by simp,rfl,rfl⟩
  | @step y w A n p r g e ih =>
    rcases mem_insert.mp u with rfl|h
    · exact ⟨_,_,_,_,_,_,g.step e,stand,by simp,rfl,rfl⟩
    obtain ⟨B,C,m,k,q,s,a,b,rfl,rfl,rfl⟩ := ih h
    exact ⟨_,_,_,_,_,_,a,b.step e,by rw [union_insert],add_assoc ..,add_assoc ..⟩

theorem Walk.rotate (g : Walk x x A n p) (u : z ∈ A) : Walk z z A n p := by
  obtain ⟨B,C,m,r,q,s,a,b,rfl,rfl,rfl⟩ := g.split u
  rw [union_comm,add_comm m,add_comm q]
  exact b.append a

end Trunk
end HH
