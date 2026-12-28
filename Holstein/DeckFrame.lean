module

public import Holstein.DeckRest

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

theorem assemble (f : Faithful j₃ p w₀) (h : 3 ≤ L) (a : 2 ≤ d) (r : Melt.Rule b τ)
    (X Q : Finset (Sites d L)) :
    Panel b τ (Wick.energy j₃ p w₀ Q) (sites j₃ X Q) (free j₃ X Q)
      (inside Xᶜ) (inside (free j₃ X Q)) :=
  ⟨⟨r,a,j₃,h,exposed j₃ X Q,f.smooth h (((grid j₃ L).extend _).trans subset_union_right) _⟩,
    spare ..,inside_foot _,fun _ g => inactive f g τ,fun _ g => bond_off g τ⟩

omit [NeZero L] in
theorem risk_mono (k : ℝ) (b : ℕ) (M : Finset (Sites d L)) (h : C ⊆ X) (x : Sites d L) :
    risk b k M C x ≤ risk b k M X x := by
  refine add_le_add le_rfl ?_
  by_cases e : x ∈ C
  · simp [fine,e,h e]
  simp [fine,e]

end Deck
end HH
