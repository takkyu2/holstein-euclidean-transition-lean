module

public import Holstein.MeltChord
public import Holstein.MeltSlip

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}

omit [NeZero L] in
theorem separate (g : Separates A R) (τ : ℝ) (p : Roads d L → Mode) :
    Separates A (energy τ R p) := by
  intro X V t W r
  have s (i : Roads d L) :
      well τ (p i) ((X+V+W) i) - well τ (p i) ((X+V) i) =
      well τ (p i) ((X+W) i) - well τ (p i) (X i) := by
    by_cases h : i ∈ A
    · simp [on_iff.mp t i (by simpa using h)]
    simp [on_iff.mp r i h]
  have q := sum_congr (s₁:=univ) rfl (fun i _ => s i)
  rw [sum_sub_distrib,sum_sub_distrib] at q
  have a := g X V t W r
  unfold rect at a
  unfold rect energy
  linarith only [a,q]

theorem Smooth.parity (s : Smooth k M R) (h : Rule b τ) (p : Roads d L → Mode) :
    Twin (energy τ R p) (energy τ R p) := by
  intro X
  simp only [energy,PiLp.neg_apply,well_even h.pos,s.even X]

end Melt
end HH
