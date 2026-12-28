module

public import Holstein.BloomProduct

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Gas.Net

open Wall
variable {V : Type} [DecidableEq V] (G : Net V)
    {A B C D : Finset V} {i j : V} {w u t : Finset V → ℝ} {p r : ℝ}
open scoped Classical
variable [Fintype V]

theorem cover_pieces (A : Finset V) : (G.pieces A).biUnion id = A := by
  ext i
  rw [mem_biUnion]
  constructor
  · rintro ⟨C,h,t⟩
    exact (G.piece.mp h).1 t
  intro h
  obtain ⟨C,l,w⟩ := G.part h
  obtain ⟨u,k,s⟩ := G.mem_clan.mp l
  exact ⟨C,G.piece.mpr ⟨s,⟨_,u⟩,k,w⟩,u⟩

theorem count_pieces (A : Finset V) : ∑ C ∈ G.pieces A, C.card = A.card := by
  have a : Set.PairwiseDisjoint (↑(G.pieces A)) id :=
    fun _ h _ u g => G.separate (G.exclude h u g)
  simpa only [G.cover_pieces,id_eq] using (card_biUnion a).symm

theorem comb_power (p : ℝ) (A : Finset V) :
    G.combine (fun C => p^C.card) A = p^A.card := by
  rw [combine,prod_pow_eq_pow_sum,G.count_pieces]

theorem comb_light (h : ∀ C, C.Nonempty → G.linked C → |w C| ≤ dilute^C.card) :
    G.Light (G.combine w) := by
  refine ⟨G.comb_empty _,fun _ _ e => G.comb_mul e _,fun A => ?_⟩
  rw [← G.comb_power dilute A,combine,combine,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun C t =>
    h C (G.piece.mp t).2.1 (G.piece.mp t).2.2.1

end Gas.Net
end HH
