module

public import Holstein.MeltRule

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

def slip (τ : ℝ) (r : Mode) (x : ℝ) := well τ r x - quad τ x

theorem well_even (h : 0 < τ) (r : Mode) (x : ℝ) : well τ r (-x) = well τ r x := by
  cases r <;> simp [well,quad,extra,Arc.rem,Arc.correct_even,Arc.solid_even h]

theorem extra_lip (h : 0 < τ) (r : Mode) (x y : ℝ) :
    |extra τ r x - extra τ r y| ≤ Arc.length*|x-y| := by
  have q := mul_nonneg Arc.length_pos.le (abs_nonneg (x-y))
  cases r <;> simp [extra,Arc.rem] <;> first | exact Arc.correct_lip h y x | exact q

theorem slip_lip (h : 0 < τ) (r : Mode) (x y : ℝ) :
    |slip τ r x - slip τ r y| ≤ (Arc.strength τ * Arc.radius + Arc.length)*|x-y| := by
  unfold slip well
  rw [add_mul]
  by_cases a : r = dry
  · simp only [ite_eq_left a]
    have p := add_le_add (Arc.solid_lip h x y) (extra_lip h r x y)
    unfold quad
    convert (abs_add_le _ _).trans p using 2
    ring
  simp only [ite_eq_right a,add_sub_cancel_left]
  exact (extra_lip h r x y).trans (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (Arc.strength_pos h).le Arc.radius_pos.le) (abs_nonneg _)))

omit [NeZero L] in
theorem split_slip (τ : ℝ) (R : Glow.Field d L → ℝ) (p : Roads d L → Mode)
    (X : Glow.Field d L) :
    Wave.flaw (Arc.strength τ) (energy τ R p) X =
      R X + ∑ i, slip τ (p i) (X i) := by
  simp only [Wave.flaw,energy,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,
    slip,quad,sum_sub_distrib,← mul_sum,add_sub_assoc]

end Melt
end HH
