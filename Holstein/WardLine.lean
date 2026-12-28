module

public import Holstein.WardRoad
public import Holstein.ResponseZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


set_option maxHeartbeats 600000 in
theorem second_line {f : E → ℝ} (d : ContDiffAt ℝ 2 f 0) (u : E) :
    deriv (deriv (fun s : ℝ => f (s • u))) 0 = fderiv ℝ (fderiv ℝ f) 0 u u := by
  have b (x : ℝ) : HasDerivAt (fun s : ℝ => s • u) u x := by
    simpa only [one_smul] using (hasDerivAt_id' x).smul_const u
  have a : Tendsto (fun s : ℝ => s • u) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [zero_smul] using (b 0).continuousAt.tendsto
  have v : deriv (fun s : ℝ => f (s • u)) =ᶠ[𝓝 0] fun s => fderiv ℝ f (s • u) u := by
    filter_upwards [a.eventually (d.eventually (by norm_num))] with x h
    exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (b x)).deriv
  rw [v.deriv_eq]
  have e := ((d.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have g : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0)
      ((fun s : ℝ => s • u) 0) := by simpa only [zero_smul] using e
  simpa only [map_zero,add_zero,zero_add,Function.comp_def] using
    ((g.comp_hasDerivAt 0 (b 0)).clm_apply (hasDerivAt_const (0:ℝ) u)).deriv

end Ward
end HH
