module

public import Holstein.OpenCube

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model

variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {a : Phase.Color}
    {B E : Finset (V × V)} {i j : V} {e e' : V × V}
open scoped Classical


def strip (D : Finset V) :=
  univ.filter fun i => ¬M.freeSite D i

theorem surface_size (A : Finset V) :
    (M.leaves A).card ≤ 2*A.card*M.dirs.card := by
  let enter := (A ×ˢ M.dirs).image (fun e => (e.1-e.2,e.2))
  apply le_trans (b:=(A ×ˢ M.dirs ∪ enter).card)
  · apply card_le_card
    intro e fe
    obtain ⟨s,b⟩ := mem_filter.mp fe
    have v := (mem_product.mp s).2
    by_cases r : e.1 ∈ A
    · exact mem_union_left _ (mem_product.mpr ⟨r,v⟩)
    have w : dst e ∈ A := not_not.mp fun n => b (iff_of_false r n)
    exact mem_union_right _ (mem_image.mpr
      ⟨(dst e,e.2),mem_product.mpr ⟨w,v⟩,by simp [dst]⟩)
  refine (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
  rw [card_product,two_mul,add_mul]

theorem strip_size (D : Finset V) (h : M.dirs.card ≤ 3) :
    (M.strip D).card ≤ 13 * Dᶜ.card := by
  have b : (M.leaves D).card ≤ 6 * Dᶜ.card := by
    have l := M.area_flip D
    unfold area at l
    have v : (M.leaves Dᶜ).card = (M.leaves D).card := by exact_mod_cast l
    rw [← v]
    exact (M.surface_size _).trans
      ((Nat.mul_le_mul_left _ h).trans_eq (by ring))
  apply le_trans (b:=(Dᶜ ∪ (M.leaves D).image Prod.fst ∪ (M.leaves D).image dst).card)
  · apply card_le_card
    intro i hi
    by_cases w : i ∈ D
    · obtain ⟨_,e,u,t⟩ := not_not.mp fun r => (mem_filter.mp hi).2 ⟨w,r⟩
      rcases t with j|j
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,u,j⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨_,u,j⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_compl.mpr w))
  refine (card_union_le ..).trans ((Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans b) _))
    (card_image_le.trans b)).trans ?_)
  omega

end Model

end Wall
end HH
