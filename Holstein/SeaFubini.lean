module

public import Holstein.SeaPass

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sea

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → ℝ≥0∞} {x v : E} {l : List E}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem circle_joint {α : Type} [MeasurableSpace α] {f : α → E → ℝ≥0∞}
    (h : Measurable (Function.uncurry f)) (l : List E) :
    Measurable (fun t : α × E => circle l (f t.1) t.2) := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    simp only [circle]
    have m : Measurable (fun t : (α × E) × ℝ => (t.1.1,t.1.2+t.2 • v)) :=
      measurable_fst.fst.prodMk
        (measurable_fst.snd.add (measurable_snd.smul_const v))
    exact (ih.comp m).lintegral_prod_right' (ν:=volume.restrict Arc.band)

theorem interchange {α : Type} [MeasurableSpace α] {f : α → E → ℝ≥0∞}
    (h : Measurable (Function.uncurry f)) (l : List E) (x : E)
    (μ : Measure α) [SFinite μ] :
    ∫⁻ t, circle l (f t) x ∂μ = circle l (fun y => ∫⁻ t, f t y ∂μ) x := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    simp only [circle]
    have m : Measurable (fun t : α × ℝ => (t.1,x+t.2 • v)) :=
      measurable_fst.prodMk (measurable_const.add (measurable_snd.smul_const v))
    rw [lintegral_lintegral_swap (f:=fun t s => circle l (f t) (x+s • v))
      ((circle_joint h l).comp m).aemeasurable]
    exact lintegral_congr fun s => ih _

theorem circle_swap {f : E → E → ℝ≥0∞} (h : Measurable (Function.uncurry f))
    (l m : List E) (x y : E) :
    circle l (fun s => circle m (f s) y) x =
      circle m (fun t => circle l (fun s => f s t) x) y := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    simp only [circle,ih]
    exact interchange (f:=fun r : ℝ => fun t => circle l (fun s => f s t) (x+r • v))
      ((circle_joint (f:=fun t s => f s t) (h.comp measurable_swap) l).comp
        ((measurable_snd).prodMk (measurable_const.add (measurable_fst.smul_const v)))) m y _

end Sea
end HH
