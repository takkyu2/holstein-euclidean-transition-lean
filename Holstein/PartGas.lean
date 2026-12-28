module

public import Holstein.Net

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net

omit [Fintype V] in
theorem group_insert (a : G.linked A) (p : i ∈ A) (v : j ∈ G.stars i) :
    G.linked (insert j A) := by
  intro C h g b
  by_cases k : (C ∩ A).Nonempty
  · by_cases e : C ∩ A = A
    · have l : A ⊆ C := inter_eq_right.mp e
      exact ⟨i,l p,j,mem_insert_self ..,fun w => b (Subset.antisymm h (insert_subset w l)),v,G.sym v⟩
    obtain ⟨r,y,s,t,d,f⟩ := a _ inter_subset_right k e
    exact ⟨r,(mem_inter.mp y).1,s,mem_insert_of_mem t,fun w => d (mem_inter.mpr ⟨w,t⟩),f⟩
  obtain ⟨x,t⟩ := g
  have e := (mem_insert.mp (h t)).resolve_right (fun l => k ⟨x,mem_inter.mpr ⟨t,l⟩⟩)
  subst x
  exact ⟨j,t,i,mem_insert_of_mem p,fun w => k ⟨i,mem_inter.mpr ⟨w,p⟩⟩,G.sym v,v⟩

theorem part (a : i ∈ A) :
    ∃ C ∈ G.clan i A, G.apart C (A \ C) := by
  have u : {i} ∈ G.clan i A := by
    refine G.mem_clan.mpr ⟨mem_singleton_self _,?_,singleton_subset_iff.mpr a⟩
    intro C h p v
    exact (v (eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨p,fun _ l => mem_singleton.mp (h l)⟩)).elim
  obtain ⟨C,h,l⟩ := exists_max_image _ card (show (G.clan i A).Nonempty from ⟨_,u⟩)
  refine ⟨C,h,disjoint_left.mpr ?_⟩
  intro j b p
  obtain ⟨m,n⟩ := mem_sdiff.mp p
  obtain ⟨t,r,v⟩ := G.halo_mem.mp b
  obtain ⟨f,s,o⟩ := G.mem_clan.mp h
  have g := l (insert j C) (G.mem_clan.mpr ⟨mem_insert_of_mem f,
    G.group_insert s r v,insert_subset m o⟩)
  rw [card_insert_of_notMem n] at g
  omega

omit [Fintype V] in
theorem largest (a : G.apart C (A \ C)) (u : G.linked B) (p : i ∈ C)
    (b : i ∈ B) (l : B ⊆ A) : B ⊆ C := by
  apply inter_eq_left.mp
  by_contra e
  obtain ⟨x,k,y,r,h,v,_⟩ := u (B ∩ C) inter_subset_left ⟨i,mem_inter.mpr ⟨b,p⟩⟩ e
  exact disjoint_left.mp a (G.halo_mem.mpr ⟨_,(mem_inter.mp k).2,v⟩)
    (mem_sdiff.mpr ⟨l r,fun q => h (mem_inter.mpr ⟨r,q⟩)⟩)

end Net

end Gas
end HH
