module

public import Holstein.MeltJoint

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

theorem exchange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : E → E → ℝ≥0∞} (h : Measurable (Function.uncurry f))
    {v : E → ℝ≥0∞} (a : Measurable v) (l m : List E) (x y : E) :
    circle l (fun G => circle m (fun F => v F * f G F) y) x =
      circle m (fun F => v F * circle l (fun G => f G F) x) y := by
  have p : Measurable (Function.uncurry (fun G F => v F * f G F)) :=
    (a.comp measurable_snd).mul h
  rw [circle_swap p]
  refine congrArg (fun B => circle m B y) (funext fun F => ?_)
  have q : Measurable (fun G : E => (G,F)) := measurable_id.prodMk measurable_const
  exact circle_mul _ (A:=fun G => f G F) (h.comp q) _ _

omit [NeZero L] in
theorem mix (τ : ℝ) (p : Roads d L → Mode) (F : Glow.Field d L) :
    circle (Sea.cube d L) (fun G => forms τ p G F) 0 = blend τ p F := by
  unfold forms blend mixed
  exact Sea.product (φ:=fun i => sample τ (p i) (F i)) (fun i => sample_meas τ (p i) (F i))

theorem integrate (h : 0 < τ) (a : cyclic R) (c : Continuous R)
    (e : Continuous O) (u : periodic O) (p : Roads d L → Mode) (D : Glow.Field d L) :
    Sea.average (sliceAt τ R p O D) =
      circle (axes d L) (fun F => readings R O F * blend τ p F) D := by
  rw [Sea.average,funext (slice_eq h a c e u p D),exchange (forms_pair h p) (readings_meas c e)]
  simp_rw [mix]

end Melt
end HH
