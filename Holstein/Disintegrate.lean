module

public import Holstein.SharedIntegral

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Mark

open MeasureTheory
open scoped ENNReal

variable {V A : Type} [Fintype V] [MeasurableSpace A]
variable {n : ℕ}

def insertLabel (n : ℕ) : (A × (Fin n → A)) ≃ᵐ (Fin (n+1) → A) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => A) 0).symm

theorem first (x : Fin n → A) (a : A) : insertLabel n (a,x) 0 = a := by
  rw [insertLabel,MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_same (α:=fun _ : Fin (n+1) => A) 0 a x

theorem tail (x : Fin n → A) (a : A) (i : Fin n) :
    insertLabel n (a,x) i.succ = x i := by
  rw [insertLabel,MeasurableEquiv.piFinSuccAbove_symm_apply,← Fin.succAbove_zero_apply]
  exact Fin.insertNth_apply_succAbove (α:=fun _ : Fin (n+1) => A) 0 a x i

theorem integrate_head (μ : Fin (n+1) → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin (n+1) → A) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi μ) =
      ∫⁻ y, ∫⁻ a, f (insertLabel n (a,y)) ∂μ 0 ∂Measure.pi (fun i : Fin n => μ i.succ) := by
  have r : MeasurePreserving (insertLabel n)
      ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) (Measure.pi μ) := by
    simpa only [Fin.succAbove_zero,insertLabel] using
      (measurePreserving_piFinSuccAbove μ 0).symm
  rw [← r.lintegral_comp hf]
  exact lintegral_prod_symm' _ (hf.comp r.measurable)

def contract (ν : Measure A) (f : (Fin (n+1) → A) → ℝ≥0∞) (y : Fin n → A) :=
  rms ν (fun a => f (insertLabel n (a,y)))

theorem contract_rms (μ : Fin (n+1) → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin (n+1) → A) → ℝ≥0∞} (hf : Measurable f) :
    rms (Measure.pi (fun i : Fin n => μ i.succ)) (contract (μ 0) f) =
      rms (Measure.pi μ) f := by
  have p : Measurable (fun x => f x ^ (2:ℝ)) := hf.pow_const _
  rw [rms,rms,integrate_head μ p]
  simp_rw [contract,rms_sq]

theorem contract_meas (ν : Measure A) [IsProbabilityMeasure ν]
    {f : (Fin (n+1) → A) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (contract ν f) :=
  rms_meas ν (hf.comp (insertLabel n).measurable)

end Mark
end HH
