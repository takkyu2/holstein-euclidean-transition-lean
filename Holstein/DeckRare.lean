module

public import Holstein.DeckSweep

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

include f in
theorem bead_rare (u : Wick.Tiny D) (θ : Sites d L → ℝ) (τ : ℝ)
    (X C : Finset (Sites d L)) (O : Glow.Field d L → ℝ≥0∞)
    {r : ℝ} (g : 0 < r) (j : r ≤ 1) (m : 256*p ≤ Net.decay*r) :
    (∑ Q with C ⊆ Q, bead j₃ τ p w₀ X O Q (D+grad θ)) ≤
      ENNReal.ofReal (r^C.card) * sweep j₃ τ p w₀ X O (D+grad θ) := by
  rw [bead_sum f,sweep_eq f u,← mul_assoc (ENNReal.ofReal (r^C.card)),← ENNReal.ofReal_mul (by positivity : 0 ≤ r^C.card)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (f.rare u θ C g j m)) bot_le

include f h in
theorem sparse (τ : ℝ) (X C : Finset (Sites d L))
    {r : ℝ} (g : 0 < r) (j : r ≤ 1) (m : 256*p ≤ Net.decay*r) :
    (∑ Q with C ⊆ Q, portion j₃ τ p w₀ X Q 1 0) ≤
      ENNReal.ofReal (r^C.card) * ∑ Q, portion j₃ τ p w₀ X Q 1 0 := by
  have e : Continuous (1 : Glow.Field d L → ℝ≥0∞) := continuous_const
  simp_rw [← sweep_mean f h e τ X 0]
  rw [← Cove.mean_mul _ (sweep_meas f h e τ X)]
  simp_rw [← bead_mean f h e τ X]
  rw [← Cove.mean_fin _ (bead_meas f h e τ X)]
  exact Cove.mono_grad 0 fun θ => bead_rare f Wick.tiny_zero θ τ X C 1 g j m

end Deck
end HH
