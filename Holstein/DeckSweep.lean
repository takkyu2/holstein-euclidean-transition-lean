module

public import Holstein.DeckDensity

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

include f h in
theorem sweep_meas (e : Continuous O) (τ : ℝ) (X : Finset (Sites d L)) :
    Measurable (sweep j₃ τ p w₀ X O) :=
  Finset.measurable_fun_sum _ (fun Q _ => bead_meas f h e τ X Q)

include f h in
theorem sweep_period (e : Rail.periodic O) (τ : ℝ) (X : Finset (Sites d L)) :
    Rail.periodic (sweep j₃ τ p w₀ X O) := by
  intro n
  refine ⟨(e n).1,fun G => sum_congr rfl fun Q _ => congrArg (_ * ·) ?_⟩
  exact (Deck.periodic (f.smooth h (Q:=Q) (subset_univ _) 1).cyclic e τ (inside Xᶜ) n).2 G

include f in
theorem bead_sum (s : Finset (Finset (Sites d L))) (τ : ℝ) (X : Finset (Sites d L))
    (O : Glow.Field d L → ℝ≥0∞) (F : Glow.Field d L) :
    (∑ Q ∈ s, bead j₃ τ p w₀ X O Q F) =
      ENNReal.ofReal (∑ Q ∈ s, Wick.price j₃ p Q * exp (-Wick.energy j₃ p w₀ Q F)) *
        (O F * bond τ (inside Xᶜ) F) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun Q _ => mul_nonneg (f.price_pos Q).le (exp_pos _).le),sum_mul]
  refine sum_congr rfl fun Q _ => ?_
  rw [bead,integrand,Melt.readings,ENNReal.ofReal_mul (f.price_pos Q).le,Rail.pos];ac_rfl

include f in
theorem sweep_eq (u : Wick.Tiny D) (θ : Sites d L → ℝ) (τ : ℝ)
    (X : Finset (Sites d L)) (O : Glow.Field d L → ℝ≥0∞) :
    sweep j₃ τ p w₀ X O (D+grad θ) =
      ENNReal.ofReal (Net.partition (w₀ (D+grad θ)) univ) *
        (O (D+grad θ) * bond τ (inside Xᶜ) (D+grad θ)) := by
  rw [sweep,bead_sum f,f.restore u θ]

end Deck
end HH
