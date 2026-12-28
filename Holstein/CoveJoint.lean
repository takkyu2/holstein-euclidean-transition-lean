module

public import Holstein.CoveMean
public import Holstein.CoveSlide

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

theorem mean_meas (l : List E) (a : Measurable A) : Measurable (mean l A) :=
  measurable_const.mul (circle_meas _ a)

theorem line_meas (l : List E) (a : Measurable A) (x v : E) :
    Measurable (fun t : ℝ => mean l A (x+t • v)) :=
  (mean_meas _ a).comp (show Continuous (fun t : ℝ => x+t • v) by fun_prop).measurable

theorem cons (l : List E) (a : Measurable A) (x v : E) :
    mean (v::l) A x = (volume Arc.band)⁻¹ * ∫⁻ t in Arc.band, mean l A (x+t • v) := by
  simp only [mean,scale,List.length_cons,circle,pow_succ']
  rw [lintegral_const_mul _ (show Measurable (fun t : ℝ => circle l A (x+t • v)) from (circle_meas _ a).comp
    (show Continuous (fun t : ℝ => x+t • v) by fun_prop).measurable)]
  rw [mul_assoc]

def idle (A : E → ℝ≥0∞) (v : E) := ∀ x (s : ℝ), A (x+s • v) = A x

omit [MeasurableSpace E] [BorelSpace E] in
theorem stable (l : List E) (j : idle A v) : idle (mean l A) v :=
  fun x s => congrArg (scale l * ·) (invariant l (fun y => j y s) x)

end Cove
end HH
