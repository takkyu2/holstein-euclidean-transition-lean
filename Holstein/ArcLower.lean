module

public import Holstein.ArcFare
public import Holstein.ArcCentre

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem tiny_interval :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ radius ∧
      ∀ y, |y| ≤ δ → G y + α/2*(0-y)^2 ≤ fare := by
  have j : Continuous (fun y : ℝ => G y+α/2*(0-y)^2) := by have := G_cont;fun_prop
  have z : (fun y : ℝ => G y+α/2*(0-y)^2) 0 < fare := by
    simpa [G_zero] using fare_pos
  obtain ⟨ε,p,q⟩ := Metric.eventually_nhds_iff.mp (j.continuousAt.eventually (gt_mem_nhds z))
  refine ⟨min radius (ε/2),lt_min radius_pos (by positivity),min_le_left _ _,fun y r => ?_⟩
  exact (q (show dist y 0 < ε by rw [Real.dist_eq,sub_zero];linarith [(le_min_iff.mp r).2])).le

theorem core_floor :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, δ * exp (-(τ^2)*fare) ≤ core τ 0 := by
  obtain ⟨δ,p,q,j⟩ := tiny_interval
  refine ⟨δ- -δ,by linarith,fun τ => ?_⟩
  let A := Set.Icc (-δ) δ
  have u : A ⊆ inside := fun y h => abs_le.mp ((abs_le.mpr h).trans q)
  have v : IntegrableOn (fun _ : ℝ => exp (-(τ^2)*fare)) A := continuous_const.integrableOn_Icc
  have w := setIntegral_mono_on v ((core_int τ 0).mono_set u) measurableSet_Icc
    fun y h => show exp (-(τ^2)*fare) ≤ fibre τ 0 y by
      rw [fibre,heat,strength,← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (j y (abs_le.mpr h)) (sq_nonneg τ)]
  unfold A at w
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal
    (by linarith)] at w
  exact w.trans (setIntegral_mono_set (core_int τ 0)
    (Eventually.of_forall fun z => (fibre_pos τ 0 z).le) (Eventually.of_forall u))

end Arc
end HH
