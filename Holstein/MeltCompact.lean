module

public import Holstein.MeltTotal
public import Holstein.MeltCircle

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

theorem compact (h : 0 < τ) (g : 0 < Arc.strength τ) (a : cyclic R) (c : Continuous R)
    (e : Continuous O) (u : periodic O) (I : Finset (Roads d L)) (D : Glow.Field d L) :
    pieces τ R I ∅ O D = constant τ I * thermal τ R I O D := by
  rw [collect h a c e u]
  simp_rw [total_zero h g,mul_left_comm (readings R O _) (constant τ I)]
  exact circle_mul _ ((readings_meas c e).mul (charge_meas τ I)) _ _

theorem vacant (h : 0 < τ) (t : 2*π ≤ Arc.strength τ) (g : Arc.strength τ ≤ unit b)
    (a : cyclic R) (c : Continuous R) (I : Finset (Roads d L)) (C : Finset (Sites d L)) :
    pieces τ R I C 1 0 ≤
      Rail.pos ((3+2*b)*(foot C).card) * (constant τ I * thermal τ R I 1 0) := by
  have e : Continuous (1 : Glow.Field d L → ℝ≥0∞) := continuous_const
  have m : Measurable (fun F => readings R 1 F * chargeAt τ I F) :=
    (readings_meas c e).mul (charge_meas τ I)
  rw [collect h a c e (periodic_one _ _),thermal,← mul_assoc,← circle_mul _ m]
  refine circle_mono _ (fun F => ?_) _
  rw [total h,constant]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (absent_bound t g I C F) bot_le) bot_le).trans_eq ?_
  ac_rfl

end Melt
end HH
