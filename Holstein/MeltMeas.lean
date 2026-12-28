module

public import Holstein.MeltField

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

section
omit [NeZero L]

theorem sample_pair (ht : 0 < τ) (r : Mode) :
    Measurable (fun p : ℝ × ℝ => sample τ r p.1 p.2) := by
  refine ((mark_meas τ r).comp measurable_snd).mul
    (Measurable.tsum fun b => Measurable.tsum fun n => ?_)
  have h := shade_cont r b
  have t := well_cont ht r
  unfold line Rail.pos quad
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  fun_prop

theorem mixed_meas (ht : 0 < τ) (r : Mode) : Measurable (mixed τ r) :=
  (sample_pair ht r).lintegral_prod_right' (ν:=volume.restrict Arc.band)

theorem blend_meas (ht : 0 < τ) (p : Roads d L → Mode) : Measurable (blend τ p) :=
  Finset.measurable_prod _ fun i _ => (mixed_meas ht _).comp
    (show Continuous fun F : Glow.Field d L => F i by fun_prop).measurable

theorem forms_pair (ht : 0 < τ) (p : Roads d L → Mode) :
    Measurable (Function.uncurry (forms τ p)) :=
  Finset.measurable_prod _ fun i _ => (sample_pair ht _).comp
    (show Continuous fun v : Glow.Field d L × Glow.Field d L =>
      (v.2 i,v.1 i) by fun_prop).measurable

theorem readings_meas (a : Continuous R) (e : Continuous O) : Measurable (readings R O) :=
  e.measurable.mul (a.neg.rexp.measurable.ennreal_ofReal)

end

end Melt
end HH
