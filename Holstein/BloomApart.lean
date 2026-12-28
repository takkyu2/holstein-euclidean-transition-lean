module

public import Holstein.GasPos

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical

theorem near_union (A B : Finset V) : G.halo (A ∪ B) = G.halo A ∪ G.halo B := by
  simp [halo,union_biUnion]

theorem near_subset (h : A ⊆ B) : G.halo A ⊆ G.halo B :=
  fun _ a => by
    obtain ⟨x,b,l⟩ := G.halo_mem.mp a
    exact G.halo_mem.mpr ⟨x,h b,l⟩

theorem reverse (a : G.apart A B) : G.apart B A := by
  refine disjoint_left.mpr fun j t p => ?_
  obtain ⟨i,u,h⟩ := G.halo_mem.mp t
  exact disjoint_left.mp a (G.halo_mem.mpr ⟨_,p,G.sym h⟩) u

theorem separate (a : G.apart A B) : Disjoint A B :=
  Disjoint.mono_left (G.extend _) a

theorem shrink (a : G.apart A B) (h : C ⊆ A) (j : D ⊆ B) : G.apart C D :=
  Disjoint.mono (G.near_subset h) j a

theorem apart_remove (a : G.apart A B) : G.apart A ((A ∪ B) \ A) := by
  refine G.shrink a Subset.rfl ?_
  intro i t
  exact (mem_union.mp (mem_sdiff.mp t).1).resolve_left (mem_sdiff.mp t).2

theorem avoid : B ⊆ D \ G.halo A ↔ B ⊆ D ∧ G.apart A B := by
  exact ⟨fun a => ⟨a.trans sdiff_subset,disjoint_right.mpr fun _ h => (mem_sdiff.mp (a h)).2⟩,
    fun a _ h => mem_sdiff.mpr ⟨a.1 h,disjoint_right.mp a.2 h⟩⟩

end Gas.Net
end HH
