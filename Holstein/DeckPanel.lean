module

public import Holstein.DeckPenalty

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {R : Glow.Field d L → ℝ} {r w : Sites d L → ℝ≥0∞} {c t₀ j₀ : ℝ≥0∞}

def integrand (τ : ℝ) (R : Glow.Field d L → ℝ) (A : Finset (Roads d L))
    (O : Glow.Field d L → ℝ≥0∞) (F : Glow.Field d L) :=
  Melt.readings R O F * bond τ A F

def total (τ : ℝ) (R : Glow.Field d L → ℝ) (A : Finset (Roads d L))
    (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :=
  Cove.mean (axes d L) (integrand τ R A O) D

structure Panel (b : ℕ) (τ : ℝ) (R : Glow.Field d L → ℝ)
    (M C : Finset (Sites d L)) (A B : Finset (Roads d L)) : Prop where
  frame : Crest.Frame b τ R M (A ∪ B)ᶜ
  apart : Disjoint A B
  cover : B ⊆ foot C
  plain : ∀ x ∈ C, idle (integrand τ R A 1) (pole x)
  rest : ∀ x ∉ C, idle (bond τ B) (pole x)

omit [NeZero L] in
theorem measurable (c : Continuous R) (e : Continuous O) (τ : ℝ) (A : Finset (Roads d L)) :
    Measurable (integrand τ R A O) := (Melt.readings_meas c e).mul (bond_meas _ _)

theorem periodic (c : Melt.cyclic R) (e : Rail.periodic O) (τ : ℝ) (A : Finset (Roads d L)) :
    Rail.periodic (integrand τ R A O) := by
  intro f
  refine ⟨(e f).1,fun G => ?_⟩
  simp only [integrand,Melt.readings,c _ _,(e f).2 G,bond_period]

end Deck
end HH
