module

public import Holstein.OrderGas

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (D : Finset V) {U : Finset V} (d : U.card ≤ 3)
open scoped Classical

def lattice (d : U.card ≤ 3) : Net V where
  stars i := insert i (U.image (i+·) ∪ U.image (i-·))
  center _ := mem_insert_self ..
  sym := by
    intro i j h
    rcases mem_insert.mp h with rfl|k
    · exact mem_insert_self ..
    refine mem_insert_of_mem (mem_union.mpr ?_)
    rcases mem_union.mp k with b|b <;> obtain ⟨t,l,rfl⟩ := mem_image.mp b
    · exact .inr (mem_image.mpr ⟨_,l,add_sub_cancel_right ..⟩)
    · exact .inl (mem_image.mpr ⟨_,l,sub_add_cancel ..⟩)
  degree i := by
    have h := (card_union_le (U.image (i+·)) (U.image (i-·))).trans
      (Nat.add_le_add (card_image_le.trans d) (card_image_le.trans d))
    exact (card_insert_le ..).trans (Nat.add_le_add_right h 1)

def fence (D U : Finset V) := (univ ×ˢ U).filter fun e => ¬(e.1 ∈ D ↔ Wall.Model.dst e ∈ D)

theorem lattice_border (g : V) :
    ((lattice d).border (shiftSet (-g) D)).card ≤ (fence D U).card := by
  let f := fun e : V × V => (if e.1 ∈ D then e.1 else Wall.Model.dst e)-g
  refine (card_le_card ?_).trans (card_image_le (f:=f) (s:=fence D U))
  intro i l
  obtain ⟨j,k⟩ := mem_filter.mp l
  obtain ⟨v,h,r⟩ := not_subset.mp k
  rw [mem_shift,sub_neg_eq_add] at j r
  refine mem_image.mpr ?_
  rcases mem_insert.mp h with rfl|y
  · exact (r j).elim
  rcases mem_union.mp y with t|t <;> obtain ⟨u,b,rfl⟩ := mem_image.mp t
  · have e : Wall.Model.dst (i+g,u) = i+u+g := add_right_comm ..
    refine ⟨(i+g,u),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,b⟩,?_⟩,by simp [f,j]⟩
    exact fun p => r (e ▸ p.mp j)
  · have e : Wall.Model.dst (i-u+g,u) = i+g := by unfold Wall.Model.dst;dsimp;abel
    refine ⟨(i-u+g,u),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,b⟩,?_⟩,by simp [f,r,e]⟩
    exact fun p => r (p.mpr (e.symm ▸ j))

end Gas
end HH
