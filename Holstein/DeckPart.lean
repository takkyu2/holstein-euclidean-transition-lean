module

public import Holstein.DeckFrame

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

def portion (j : d ≤ 3) (τ p : ℝ) (w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ)
    (X Q : Finset (Sites d L)) (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :=
  ENNReal.ofReal (Wick.price j p Q) * total τ (Wick.energy j p w Q) (inside Xᶜ) O D

theorem law (f : Faithful j₃ p w₀) (h : 3 ≤ L) (a : 2 ≤ d) (r : Melt.Rule b τ)
    (X Q : Finset (Sites d L)) :
    Crest.Law b (Arc.strength τ) (fun F => portion j₃ τ p w₀ X Q (Wave.defect F) 0)
      (portion j₃ τ p w₀ X Q 1)
      (fun x => risk b (Arc.strength τ) (sites j₃ X Q) X x * portion j₃ τ p w₀ X Q 1 0) := by
  have q := assemble f h a r X Q
  have y := q.restore.bound (w':=fun x => risk b (Arc.strength τ) (sites j₃ X Q) X x *
    total τ (Wick.energy j₃ p w₀ Q) (inside Xᶜ) 1 0)
    fun x => mul_le_mul_of_nonneg_right (risk_mono _ _ _ sdiff_subset x) bot_le
  have g := y.scale (ENNReal.ofReal (Wick.price j₃ p Q))
  simp only [mul_left_comm (ENNReal.ofReal (Wick.price j₃ p Q)) (risk _ _ _ _ _)] at g
  exact g

end Deck
end HH
