module

public import Holstein.MeltFlaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Crest

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea Melt
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {Y Z : Finset (Sites d L)} {p : Roads d L → Mode}

theorem project {α : Type} [DecidableEq α] (A B : Finset α) (f : Finset α → ℝ≥0∞) :
    ∑ T ∈ A.powerset, f (T \ B) ≤ 2^B.card * ∑ T ∈ A.powerset, f T := by
  let j := fun T : Finset α => (T ∩ B,T \ B)
  have a : Function.Injective j := by
    intro X Y e
    have i : X ∩ B = Y ∩ B := congrArg Prod.fst e
    have t : X \ B = Y \ B := congrArg Prod.snd e
    ext x
    by_cases g : x ∈ B
    · simpa [g] using (show x ∈ X ∩ B ↔ x ∈ Y ∩ B by rw [i])
    simpa [g] using (show x ∈ X \ B ↔ x ∈ Y \ B by rw [t])
  have w : A.powerset.image j ⊆ B.powerset ×ˢ A.powerset := by
    intro i h
    obtain ⟨X,e,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp e))⟩
  rw [← sum_image (f:=fun p : Finset α × Finset α => f p.2) a.injOn]
  refine (sum_le_sum_of_subset w).trans_eq ?_
  simp [sum_product,nsmul_eq_mul]

omit [NeZero L] in
theorem crowd_bound (M C : Finset (Sites d L)) (T : Finset (Roads d L)) :
    Flip.count (crowd M T) C ≤ Flip.count M C + (T ∩ foot C).card := by
  have h : C ∩ crowd M T ⊆ C ∩ M ∪ (T ∩ foot C).image Prod.fst := by
    intro x t
    obtain ⟨a,w⟩ := mem_inter.mp t
    rcases mem_union.mp w with u|u
    · exact mem_union_left _ (mem_inter.mpr ⟨a,u⟩)
    obtain ⟨i,g,rfl⟩ := mem_image.mp u
    exact mem_union_right _ (mem_image_of_mem _ (mem_inter.mpr ⟨g,mem_product.mpr ⟨a,mem_univ _⟩⟩))
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

end Crest
end HH
