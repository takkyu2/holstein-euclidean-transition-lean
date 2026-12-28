module

public import Holstein.Traversal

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

def atSite (v : V) : Finset (V × V) :=
  M.dirs.image (fun t => (v,t)) ∪ M.dirs.image (fun t => (v-t,t))

def near (v : V) := insert v ((M.atSite v).image Prod.fst ∪ (M.atSite v).image dst)
def along (e : V × V) := ((M.near e.1) ∪ M.near (dst e)).biUnion M.atSite

omit [Fintype V] in
theorem at_bound (v : V) : (M.atSite v).card ≤ M.dirs.card + M.dirs.card :=
  (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype V] in
theorem near_bound (v : V) : (M.near v).card ≤ 1 + 4*M.dirs.card := by
  refine (card_insert_le ..).trans ?_
  have a := (card_union_le ((M.atSite v).image Prod.fst) ((M.atSite v).image dst)).trans
    (Nat.add_le_add (card_image_le.trans (M.at_bound v)) (card_image_le.trans (M.at_bound v)))
  omega

omit [Fintype V] in
theorem along_bound (d : M.dirs.card ≤ 3) (e : V × V) :
    (M.along e).card ≤ 156 := by
  have h := (card_union_le (M.near e.1) (M.near (dst e))).trans
    (Nat.add_le_add (M.near_bound _) (M.near_bound _))
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum fun i _ => (M.at_bound i).trans (show _ ≤ 6 by omega)).trans ?_
  rw [sum_const,smul_eq_mul]
  omega

theorem at_link (g : e ∈ M.links) (t : touches e i) : e ∈ M.atSite i := by
  have h := (mem_product.mp g).2
  rw [atSite,mem_union]
  rcases t with rfl|rfl
  · exact .inl (mem_image.mpr ⟨_,h,rfl⟩)
  exact .inr (mem_image.mpr ⟨_,h,by simp [dst]⟩)

theorem near_link (h : i = j ∨ M.adjacent i j) : j ∈ M.near i := by
  rcases h with rfl|⟨e,b,s,t⟩
  · exact mem_insert_self ..
  have u := M.at_link b s
  refine mem_insert_of_mem (mem_union.mpr ?_)
  rcases t with rfl|rfl
  · exact .inl (mem_image_of_mem _ u)
  exact .inr (mem_image_of_mem _ u)

theorem touches_in (g : e' ∈ M.links) (p : M.touch e e') : e' ∈ M.along e := by
  obtain ⟨i,j,l,b,h⟩ := p
  refine mem_biUnion.mpr ⟨j,mem_union.mpr ?_,M.at_link g b⟩
  rcases l with rfl|rfl
  · exact .inl (M.near_link h)
  exact .inr (M.near_link h)

end Model

end Wall
end HH
