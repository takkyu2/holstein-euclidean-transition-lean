module

public import Holstein.CrestMarks
public import Holstein.CrestMany

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Crest

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea Melt
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {Y Z : Finset (Sites d L)} {p : Roads d L → Mode}

omit [NeZero L] in
-- The site price includes the entropy of the lost signs.
theorem decrease (b : ℕ) (M C : Finset (Sites d L)) (x : Sites d L) (T : Finset (Roads d L)) :
    Flip.price b (crowd M T) x C * Rail.pos (-5000*Trunk.rate b*(T ∩ foot C).card) ≤
      Flip.price b M x C := by
  rw [Flip.price,Flip.price,← pos_add]
  apply Rail.pos_mono
  have a : (Flip.count (crowd M T) C:ℝ) ≤ Flip.count M C + ((T ∩ foot C).card:ℝ) :=
    by exact_mod_cast crowd_bound M C T
  have t : 0 ≤ Trunk.rate b := by linarith only [rate_min b]
  linarith only [mul_le_mul_of_nonneg_left a t,
    mul_nonneg t (Nat.cast_nonneg (α:=ℝ) (T ∩ foot C).card)]

theorem ticket (h : Rule b τ) (v : T ⊆ Iᶜ) (a : bounded G) (R : Glow.Field d L → ℝ)
    (M C : Finset (Sites d L)) (x : Sites d L) :
    marks τ (optionAt I T ∅) G * (Flip.price b (crowd M T) x C *
      Flip.bare (Arc.strength τ) (coolOff τ R I T C) (wipe C (centers (optionAt I T ∅) G)) 1 0)
      ≤ Flip.price b M x C * sliceAt τ R (release I T C) 1 0 G := by
  rw [sliceAt,reset,coolOff,mul_left_comm,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  refine (mul_le_mul_of_nonneg_left (cost_marks h v a C) bot_le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (decrease ..) bot_le

end Crest
end HH
