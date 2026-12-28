module

public import Holstein.DeckPart
public import Holstein.CoveLimit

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
variable (f : Faithful j₃ p w₀) (h : 3 ≤ L)

def bead (j : d ≤ 3) (τ p : ℝ) (w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ)
    (X : Finset (Sites d L)) (O : Glow.Field d L → ℝ≥0∞) (Q : Finset (Sites d L))
    (F : Glow.Field d L) :=
  ENNReal.ofReal (Wick.price j p Q) * integrand τ (Wick.energy j p w Q) (inside Xᶜ) O F

def sweep (j : d ≤ 3) (τ p : ℝ) (w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ)
    (X : Finset (Sites d L)) (O : Glow.Field d L → ℝ≥0∞) (F : Glow.Field d L) :=
  ∑ Q, bead j τ p w X O Q F

include f h

theorem bead_meas (e : Continuous O) (τ : ℝ) (X Q : Finset (Sites d L)) :
    Measurable (bead j₃ τ p w₀ X O Q) :=
  measurable_const.mul (measurable (f.smooth h (Q:=Q) (subset_univ _) 1).cont e _ _)

theorem bead_mean (e : Continuous O) (τ : ℝ) (X Q : Finset (Sites d L)) (D : Glow.Field d L) :
    Cove.mean (axes d L) (bead j₃ τ p w₀ X O Q) D = portion j₃ τ p w₀ X Q O D :=
  Cove.mean_mul _ (measurable (f.smooth h (Q:=Q) (subset_univ _) 1).cont e _ _) _ _

theorem sweep_mean (e : Continuous O) (τ : ℝ) (X : Finset (Sites d L)) (D : Glow.Field d L) :
    Cove.mean (axes d L) (sweep j₃ τ p w₀ X O) D = ∑ Q, portion j₃ τ p w₀ X Q O D := by
  unfold sweep
  rw [Cove.mean_sum _ (bead_meas f h e τ X)]
  exact sum_congr rfl fun Q _ => bead_mean f h e τ X Q D

end Deck
end HH
