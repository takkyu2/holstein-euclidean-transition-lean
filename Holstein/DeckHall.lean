module

public import Holstein.DeckLaw
public import Holstein.BoughFaith

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove Gas Wick
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {R : Glow.Field d L → ℝ} {r w : Sites d L → ℝ≥0∞} {c t₀ j₀ : ℝ≥0∞}
variable {j₃ : d ≤ 3} {X Q Y : Finset (Sites d L)}
    {w₀ : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}

def inside (X : Finset (Sites d L)) := univ.filter fun e : Roads d L =>
  (streets d L e).1 ∈ X ∧ (streets d L e).2 ∈ X

def edgeSet (X : Finset (Sites d L)) :=
  univ.filter fun x => ∃ i : Fin d, ¬ (x ∈ X ↔ x+Period.shift i ∈ X)

def free (j : d ≤ 3) (X Q : Finset (Sites d L)) := X \ (grid j L).halo Q

def sites (j : d ≤ 3) (X Q : Finset (Sites d L)) :=
  edgeSet X ∪ (grid j L).halo ((grid j L).halo Q)

theorem interior : i ∈ inside X ↔ (streets d L i).1 ∈ X ∧ (streets d L i).2 ∈ X := by
  simp [inside]

theorem inside_foot (X : Finset (Sites d L)) : inside X ⊆ foot X :=
  fun _ t => mem_product.mpr ⟨(interior.mp t).1,mem_univ _⟩

theorem spare (j : d ≤ 3) (X Q : Finset (Sites d L)) : Disjoint (inside Xᶜ) (inside (free j X Q)) :=
  disjoint_left.mpr fun _ h g => (mem_compl.mp (interior.mp h).1)
    (mem_sdiff.mp (interior.mp g).1).1

theorem exposed (j : d ≤ 3) (X Q : Finset (Sites d L)) :
    (inside Xᶜ ∪ inside (free j X Q))ᶜ ⊆ foot (sites j X Q) := by
  rintro ⟨x,i⟩ a
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  by_contra e
  have h : x ∈ X ↔ x+Period.shift i ∈ X :=
    not_not.mp fun d => e (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,i,d⟩))
  have y := (mem_compl.mp a)
  by_cases b : x ∈ X
  · have z : x ∉ (grid j L).halo ((grid j L).halo Q) := fun u => e (mem_union_right _ u)
    exact y (mem_union_right _ (interior.mpr ⟨mem_sdiff.mpr ⟨b,fun t => z ((grid j L).extend _ t)⟩,
      mem_sdiff.mpr ⟨h.mp b,fun t => z ((grid j L).halo_mem.mpr
        ⟨_,t,(grid j L).sym (Shard.adjacent j (x,i))⟩)⟩⟩))
  exact y (mem_union_left _ (interior.mpr
    ⟨mem_compl.mpr b,mem_compl.mpr (mt h.mpr b)⟩))

end Deck
end HH
