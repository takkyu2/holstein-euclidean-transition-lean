module

public import Holstein.CoveMean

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
theorem same (x : E) (g : ∀ y ∈ Wave.space l, A (x+y) = B (x+y)) :
    mean l A x = mean l B x := by
  apply congrArg (scale l * ·)
  induction l generalizing x with
  | nil => simpa only [circle,add_zero] using g 0 (Submodule.zero_mem _)
  | cons u l ih =>
    simp only [circle]
    refine lintegral_congr fun s => ih _ ?_
    intro y h
    rw [add_assoc]
    exact g _ (Wave.space_iff.mpr ⟨s,y,h,rfl⟩)

omit [MeasurableSpace E] [BorelSpace E] in
theorem mono (l : List E) (g : ∀ x, A x ≤ B x) (x : E) :
    mean l A x ≤ mean l B x :=
  mul_le_mul_of_nonneg_left (circle_mono _ g _) bot_le

omit [MeasurableSpace E] [BorelSpace E] in
theorem shift (l : List E) (A : E → ℝ≥0∞) (x v : E) :
    mean l A (x+v) = mean l (fun y => A (y+v)) x := by
  rw [mean,mean,circle_shift]

end Cove
end HH
