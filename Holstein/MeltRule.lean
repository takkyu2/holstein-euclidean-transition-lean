module

public import Holstein.MeltCompact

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

structure Rule (b : ℕ) (τ : ℝ) : Prop where
  pos : 0 < τ
  cool : Cool b (Arc.strength τ)
  first : 100*Arc.length ≤ Trunk.rate b
  second : 128*Arc.price ≤ Arc.strength τ
  tail : ∀ y, |y| ≤ π → mark τ wet y ≤ Rail.pos (-5000*Trunk.rate b)

structure Smooth (k : ℝ) (M : Finset (Sites d L)) (R : Glow.Field d L → ℝ) : Prop where
  cyclic : cyclic R
  cont : Continuous R
  even : Twin R R
  chord : ∀ x v, |Wave.chord R x v| ≤ ‖v‖^2
  lip : ∀ x v, |R (x+v) - R x| ≤ ∑ e, |v e|
  sep : ∀ Y l, Plan k Y l → M ⊆ cores Y l → ∀ A, Clean (regions Y l) A → Separates A R

theorem Rule.strength (h : Rule b τ) : 2*π ≤ Arc.strength τ :=
  by linarith only [h.cool.large,pi_le_four]

theorem Rule.slope (h : Rule b τ) :
    1 + (Arc.strength τ * Arc.radius + Arc.length) ≤ unit b := by
  unfold Arc.radius
  linarith only [h.cool.lo,h.cool.hi,h.first,rate_min b]

theorem Rule.cap (h : Rule b τ) (x v : ℝ) (r : Mode) :
    |extra τ r (x+v) + extra τ r (x-v) - 2*extra τ r x| ≤ Arc.strength τ/128 * v^2 := by
  have s : |Arc.rem τ (x+v)+Arc.rem τ (x-v)-2*Arc.rem τ x| ≤ Arc.strength τ/128 * v^2 := by
    rw [show Arc.rem τ (x+v)+Arc.rem τ (x-v)-2*Arc.rem τ x =
      Arc.correct τ (x+v)+Arc.correct τ (x-v)-2*Arc.correct τ x by unfold Arc.rem;ring]
    exact (Arc.correct_quad h.pos x v).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h.second]) (sq_nonneg _))
  have := h.cool.pos
  cases r <;> simp only [extra] <;> first | exact s | simp;positivity

end Melt
end HH
