module

public import Holstein.MeltFactor
public import Holstein.MeltMeas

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

def sliceAt (τ : ℝ) (R : Glow.Field d L → ℝ) (p : Roads d L → Mode)
    (O : Glow.Field d L → ℝ≥0∞) (D G : Glow.Field d L) :=
  marks τ p G * Flip.bare (Arc.strength τ) (energy τ R p) (centers p G) O D

theorem slice_eq (h : 0 < τ) (a : cyclic R) (c : Continuous R)
    (e : Continuous O) (u : periodic O) (p : Roads d L → Mode) (D G : Glow.Field d L) :
    sliceAt τ R p O D G = circle (axes d L)
      (fun F => readings R O F * forms τ p G F) D := by
  rw [sliceAt,Sea.lift u e (energy_cont h c _),← circle_mul _
    (measured_spread e (energy_cont h c _) _ _)]
  simp_rw [expand_lines a]

theorem left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {f : E → E → ℝ≥0∞}
    (z : Measurable (Function.uncurry f)) (l : List E) (y : E) :
    Measurable (fun x => circle l (f x) y) := by
  have m : Measurable (fun x : E => (x,y)) := measurable_id.prodMk measurable_const
  exact (circle_joint z l).comp m

omit [NeZero L] in
theorem joint (h : 0 < τ) (c : Continuous R) (e : Continuous O) (p : Roads d L → Mode) :
    Measurable (Function.uncurry (fun G F => readings R O F * forms τ p G F)) := by
  change Measurable (fun t : Glow.Field d L × Glow.Field d L =>
    readings R O t.2 * forms τ p t.1 t.2)
  exact ((readings_meas c e).comp measurable_snd).mul (forms_pair h p)

theorem slice_meas (h : 0 < τ) (a : cyclic R) (c : Continuous R)
    (e : Continuous O) (u : periodic O) (p : Roads d L → Mode) (D : Glow.Field d L) :
    Measurable (sliceAt τ R p O D) := by
  let f := fun G F => readings R O F * forms τ p G F
  have z := joint h c e p
  rw [funext (slice_eq h a c e u p D)]
  exact left (f:=f) z (axes d L) D

end Melt
end HH
