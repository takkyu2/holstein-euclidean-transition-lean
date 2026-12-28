module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace HH
namespace Mark

variable {V A : Type} [Fintype V] [MeasurableSpace A]

def rms (μ : Measure A) (f : A → ℝ≥0∞) :=
  (∫⁻ x, f x ^ (2:ℝ) ∂μ) ^ ((1:ℝ)/2)

theorem rms_sq (μ : Measure A) (f : A → ℝ≥0∞) :
    rms μ f ^ (2:ℝ) = ∫⁻ x, f x ^ (2:ℝ) ∂μ := by
  rw [rms,← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_one]

theorem rms_const (μ : Measure A) [IsProbabilityMeasure μ] (c : ℝ≥0∞) :
    rms μ (fun _ => c) = c := by
  rw [rms,lintegral_const,measure_univ,mul_one,← ENNReal.rpow_mul]
  norm_num

theorem rms_meas {B : Type} [MeasurableSpace B] (μ : Measure A) [SFinite μ]
    {f : A × B → ℝ≥0∞} (h : Measurable f) :
    Measurable fun y => rms μ (fun x => f (x,y)) := by
  have e : Measurable (fun p => f p ^ (2:ℝ)) := h.pow_const _
  exact (e.lintegral_prod_left' (μ:=μ)).pow_const _

theorem two_end (μ : Measure A) [IsProbabilityMeasure μ] (u v : V) (d : u ≠ v)
    (f : V → A → ℝ≥0∞) (hf : ∀ w, Measurable (f w))
    (away : ∀ w, w ≠ u → w ≠ v → ∀ x y, f w x = f w y) :
    (∫⁻ x, ∏ w, f w x ∂μ) ≤ ∏ w, rms μ (f w) := by
  classical
  let R := (univ.erase u).erase v
  have r (w) (hw : w ∈ R) (x : A) : f w x = rms μ (f w) := by
    have h := away w (ne_of_mem_erase (mem_erase.mp hw).2) (ne_of_mem_erase hw)
    have g : f w = fun _ => f w x := funext fun y => h y x
    exact (rms_const μ (f w x)).symm.trans (congrArg (rms μ) g.symm)
  have p (g : V → ℝ≥0∞) : ∏ w, g w = g u * g v * ∏ w ∈ R, g w := by
    rw [← mul_prod_erase univ g (mem_univ u),
      ← mul_prod_erase _ g (mem_erase.mpr ⟨d.symm,mem_univ v⟩),mul_assoc]
  have t (x : A) : ∏ w, f w x = f u x * f v x * ∏ w ∈ R, rms μ (f w) := by
    rw [p]
    exact congrArg (_ * ·) (prod_congr rfl fun w hw => r w hw x)
  simp_rw [t]
  rw [p (fun w => rms μ (f w)),lintegral_mul_const (f:=fun x => f u x * f v x) _ ((hf u).mul (hf v))]
  exact mul_le_mul_left (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf u).aemeasurable (hf v).aemeasurable) _

end Mark
end HH
