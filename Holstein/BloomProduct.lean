module

public import Holstein.BloomPieces

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical

theorem pieces_union (e : G.apart A B) : G.pieces (A ∪ B) = G.pieces A ∪ G.pieces B := by
  ext C
  rw [mem_union]
  constructor
  · intro h
    obtain ⟨k,⟨i,t⟩,p,-⟩ := G.piece.mp h
    rcases mem_union.mp (k t) with l|l
    · exact .inl (G.extract_piece h (G.largest (G.apart_remove e) p l t k))
    rw [union_comm] at k h
    exact .inr (G.extract_piece h (G.largest (G.apart_remove (G.reverse e)) p l t k))
  rintro (u|u)
  · exact G.inherit_piece e u
  rw [union_comm]
  exact G.inherit_piece (G.reverse e) u

theorem pieces_disjoint (e : G.apart A B) : Disjoint (G.pieces A) (G.pieces B) := by
  refine disjoint_left.mpr fun C h g => ?_
  obtain ⟨k,⟨i,t⟩,-⟩ := G.piece.mp h
  exact disjoint_left.mp (G.separate e) (k t) ((G.piece.mp g).1 t)

theorem single_piece (n : A.Nonempty) (l : G.linked A) : G.pieces A = {A} := by
  ext C
  rw [G.piece,mem_singleton]
  constructor
  · rintro ⟨k,⟨i,t⟩,-,p⟩
    exact Subset.antisymm k (G.largest p l t (k t) Subset.rfl)
  rintro rfl
  exact ⟨Subset.rfl,n,l,by simp [apart]⟩

def combine (f : Finset V → ℝ) (A : Finset V) := ∏ C ∈ G.pieces A, f C

theorem comb_empty (w : Finset V → ℝ) : G.combine w ∅ = 1 := by simp [combine,pieces,filter_singleton]

theorem comb_one (n : A.Nonempty) (l : G.linked A) (w : Finset V → ℝ) :
    G.combine w A = w A := by rw [combine,G.single_piece n l,prod_singleton]

theorem comb_mul (e : G.apart A B) (w : Finset V → ℝ) :
    G.combine w (A ∪ B) = G.combine w A * G.combine w B := by
  rw [combine,G.pieces_union e,prod_union (G.pieces_disjoint e)];rfl

end Gas.Net
end HH
