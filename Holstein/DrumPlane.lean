module

public import Holstein.WaveReplace

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {l j : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

def plane : List E → Measure E
  | [] => Measure.dirac 0
  | v::l => ((volume : Measure ℝ).prod (plane l)).map (fun z => z.1 • v + z.2)

omit [SecondCountableTopology E] in
instance plane_sfinite (l : List E) : SFinite (plane l) := by
  induction l with
  | nil => rw [plane];infer_instance
  | cons v l ih => rw [plane];infer_instance

theorem sheet (l : List E) (h : Measurable P) (x : E) :
    ∫⁻ u, P (x+u) ∂plane l = over l P x := by
  induction l generalizing x with
  | nil => simp [plane,over]
  | cons v l ih =>
    rw [plane,lintegral_map (show Measurable (fun z => P (x+z)) by fun_prop)
      (show Measurable (fun z : ℝ × E => z.1 • v + z.2) by fun_prop)]
    rw [lintegral_prod _ (by fun_prop),over]
    exact lintegral_congr (fun t => by simp only [← add_assoc];exact ih _)

theorem origin (l : List E) (h : Measurable P) :
    ∫⁻ u, P u ∂plane l = over l P 0 := by simpa using sheet l h 0

end Drum
end HH
