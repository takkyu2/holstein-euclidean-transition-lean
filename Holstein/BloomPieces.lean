module

public import Holstein.BloomApart

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical

def pieces (A : Finset V) := A.powerset.filter fun C => C.Nonempty ∧ G.linked C ∧ G.apart C (A \ C)

theorem piece : C ∈ G.pieces A ↔ C ⊆ A ∧ C.Nonempty ∧ G.linked C ∧ G.apart C (A \ C) := by
  simp [pieces]

theorem exclude (a : C ∈ G.pieces A) (b : D ∈ G.pieces A) (h : C ≠ D) : G.apart C D := by
  obtain ⟨k,-,v,w⟩ := G.piece.mp a
  obtain ⟨l,-,u,f⟩ := G.piece.mp b
  refine G.shrink w Subset.rfl fun i e => mem_sdiff.mpr ⟨l e,fun x => ?_⟩
  exact h (Subset.antisymm (G.largest f v e x k) (G.largest w u x e l))

theorem inherit_piece (e : G.apart A B) (h : C ∈ G.pieces A) : C ∈ G.pieces (A ∪ B) := by
  obtain ⟨a,t,p,v⟩ := G.piece.mp h
  refine G.piece.mpr ⟨a.trans subset_union_left,t,p,disjoint_left.mpr fun i s u => ?_⟩
  obtain ⟨g,l⟩ := mem_sdiff.mp u
  rcases mem_union.mp g with g|g
  · exact disjoint_left.mp v s (mem_sdiff.mpr ⟨g,l⟩)
  exact disjoint_left.mp e (G.near_subset a s) g

theorem extract_piece (h : C ∈ G.pieces (A ∪ B)) (g : C ⊆ A) : C ∈ G.pieces A := by
  obtain ⟨-,t,p,v⟩ := G.piece.mp h
  exact G.piece.mpr ⟨g,t,p,G.shrink v Subset.rfl (sdiff_subset_sdiff_left _ subset_union_left)⟩

end Gas.Net
end HH
