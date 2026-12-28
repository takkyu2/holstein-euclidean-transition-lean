module

public import Holstein.CoveMultiply
public import Holstein.CoveOrbit

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Cove

open scoped ENNReal
open Sea
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {A B : E → ℝ≥0∞} {x v : E} {l : List E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem reflect (l : List E) (a : ∀ y, A (-y) = A y) (x : E) :
    circle l A (-x) = circle l A x := by
  induction l generalizing x with
  | nil => exact a x
  | cons v l ih =>
    have h := Melt.reverse_band (fun t => circle l A (x+t • v))
    simp only [circle]
    rw [← h]
    refine lintegral_congr fun t => ?_
    rw [neg_smul,show -x+t • v = -(x + -(t • v)) by abel,ih]

theorem mean_add (l : List E) (a : Measurable A) (_b : Measurable B) (x : E) :
    mean l (fun y => A y+B y) x = mean l A x + mean l B x := by
  have w : circle l (fun y => A y+B y) x = circle l A x + circle l B x := by
    induction l generalizing x with
    | nil => rfl
    | cons v l ih =>
      simp only [circle,ih]
      exact lintegral_add_left ((circle_meas _ a).comp
        (show Continuous (fun t : ℝ => x+t • v) by fun_prop).measurable) _
  rw [mean,w,mul_add];rfl

end Cove
end HH
