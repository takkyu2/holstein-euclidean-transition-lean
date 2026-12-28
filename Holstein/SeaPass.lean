module

public import Holstein.SeaBand

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sea

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → ℝ≥0∞} {x v : E} {l : List E}
variable [MeasurableSpace E] [BorelSpace E]

theorem circle_tsum {α : Type} [Countable α] (l : List E)
    {H : α → E → ℝ≥0∞} (m : ∀ i, Measurable (H i)) (x : E) :
    circle l (fun z => ∑' i, H i z) x = ∑' i, circle l (H i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    simp only [circle,ih]
    exact lintegral_tsum fun i => ((circle_meas l (m i)).comp
      (show Continuous (fun t : ℝ => x+t • v) by fun_prop).measurable).aemeasurable

theorem circle_mul (l : List E) (m : Measurable A) (c : ℝ≥0∞) (x : E) :
    circle l (fun z => c*A z) x = c*circle l A x := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    simp only [circle,ih]
    exact lintegral_const_mul _ ((circle_meas l m).comp
      (show Continuous (fun t : ℝ => x+t • v) by fun_prop).measurable)

theorem open_line (l : List E) (m : Measurable A) (v x : E) :
    over (v::l) A x = ∫⁻ t in Arc.band, ∑' n : ℤ, over l A ((x+t • v)+Arc.step n • v) := by
  simp only [over]
  rw [roll (fun t : ℝ => over l A (x+t • v)) ((measured l m).comp
    (show Continuous (fun t : ℝ => x+t • v) by fun_prop).measurable)]
  simp only [add_smul,add_assoc]

theorem circle_sum {α : Type} [Fintype α] (l : List E)
    {H : α → E → ℝ≥0∞} (m : ∀ i, Measurable (H i)) (x : E) :
    circle l (fun z => ∑ i, H i z) x = ∑ i, circle l (H i) x := by
  simpa only [tsum_fintype] using circle_tsum l m x

end Sea
end HH
