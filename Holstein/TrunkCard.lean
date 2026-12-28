module

public import Holstein.TrunkCount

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
variable [NeZero L]

theorem Tree.route (h : Tree X A) : ∃ x n r, Walk x x A n r := by
  induction h with
  | leaf => exact ⟨_,_,_,Walk.stand⟩
  | fork _ _ _ i j _ _ ih jh =>
    obtain ⟨_,_,_,u⟩ := ih
    obtain ⟨_,_,_,v⟩ := jh
    exact ⟨_,_,_,(u.rotate i).join (v.rotate j)⟩

theorem ticket_mem (h : x ∈ A) : (x,A) ∈ atlas x (ticket x A) := by
  obtain ⟨y,n,r,u⟩ := (build ⟨_,h⟩).route
  exact Nat.sInf_mem (s:={m | (x,A) ∈ atlas x m})
    ⟨n+r,atlas_iff.mpr ⟨n,r,u.rotate h,le_rfl⟩⟩

theorem ticket_count (t : d ≤ 3) (x : Sites d L) (n : ℕ) :
    (univ.filter fun A => x ∈ A ∧ ticket x A ≤ n).card ≤ 2^(4096*n) := by
  have u : (univ.filter fun A => x ∈ A ∧ ticket x A ≤ n) ⊆ (atlas x n).image Prod.snd := by
    intro A g
    obtain ⟨_,h,e⟩ := mem_filter.mp g
    obtain ⟨m,r,p,j⟩ := atlas_iff.mp (ticket_mem h)
    exact mem_image.mpr ⟨(x,A),atlas_iff.mpr ⟨m,r,p,j.trans e⟩,rfl⟩
  exact (card_le_card u).trans (card_image_le.trans (atlas_size t _ _))

end Trunk
end HH
