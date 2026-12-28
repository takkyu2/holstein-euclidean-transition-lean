module

public import Holstein.ArcCut

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def packet (τ x : ℝ) := exp (-solid τ x) + ∫ y in band, tail τ y*exp (-wet τ y x)
def weight (τ x : ℝ) := exp (-rem τ x)*packet τ x
def scale (τ : ℝ) := exp (-correct τ 0)*τ*core τ 0

theorem core_ratio (τ x : ℝ) : core τ 0 * exp (-solid τ x) = core τ x := by
  unfold solid centre
  rw [neg_sub,show -log (core τ 0) - -log (core τ x) = log (core τ x)-log (core τ 0) by ring,
    Real.exp_sub,Real.exp_log (core_pos _ _),Real.exp_log (core_pos _ _),
    mul_div_cancel₀ _ (core_pos _ _).ne']

theorem packet_value (τ x : ℝ) :
    (∫ y in band, fibre τ x y) = core τ 0 * packet τ x := by
  have w : IntegrableOn (inside.indicator (fibre τ x)) band :=
    ((core_int τ x).integrable_indicator measurableSet_Icc).integrableOn
  rw [packet,mul_add,core_ratio,← integral_const_mul]
  have e : (∫ y in band, inside.indicator (fibre τ x) y) = core τ x := by
    rw [integral_indicator (show MeasurableSet inside from measurableSet_Icc),
      Measure.restrict_restrict (show MeasurableSet inside from measurableSet_Icc),Set.inter_eq_self_of_subset_left contained]
    rfl
  rw [← e,← integral_add w ((tail_int τ x).const_mul (core τ 0))]
  exact integral_congr_ae (Eventually.of_forall (bit τ x))

theorem rem_step (τ x : ℝ) (n : ℤ) : rem τ (x-step n) = rem τ x := by
  unfold rem
  rw [step,← zsmul_eq_mul,sub_eq_add_neg x,← neg_smul]
  rw [(show Function.Periodic (correct τ) (2*π) from correct_period τ).zsmul (-n) x]

end Arc
end HH
