module

public import Holstein.MeltMode

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {τ k x y z : ℝ}

theorem shade_cont (r : Mode) (b : Bool) : Continuous (shade r b) := by
  unfold shade
  cases b
  · exact choose_cont _
  exact (choose_cont _).neg

theorem line_meas (τ : ℝ) (r : Mode) (x : ℝ) (b : Bool) :
    Measurable (fun y => line τ r x y b) := by
  unfold line Rail.pos quad
  have := shade_cont r b
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  fun_prop

theorem sample_meas (τ : ℝ) (r : Mode) (x : ℝ) : Measurable (sample τ r x) :=
  (mark_meas τ r).mul (Measurable.tsum fun b => Measurable.tsum fun _ =>
    line_meas _ _ _ b)

theorem reverse_band (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Arc.band, f (-y)) = ∫⁻ y in Arc.band, f y := by
  rw [Arc.band,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [← lintegral_indicator measurableSet_Icc,← lintegral_indicator measurableSet_Icc,
    ← lintegral_neg_eq_self ((Set.Icc (-π) π).indicator f)]
  refine lintegral_congr fun y => ?_
  simp only [Set.indicator,Set.mem_Icc,← abs_le,abs_neg]

theorem both_signs (τ : ℝ) (r : Mode) (x : ℝ) :
    mixed τ r x = 2 * ∑' n : ℤ,
      ∫⁻ y in Arc.band, mark τ r y * line τ r (x-Arc.step n) y false := by
  have a (b : Bool) (n : ℤ) : Measurable (fun y =>
      mark τ r y * line τ r (x-Arc.step n) y b) :=
    (mark_meas τ r).mul (line_meas ..)
  have t (n : ℤ) (y : ℝ) :
      mark τ r y * line τ r (x-Arc.step n) y true =
        mark τ r (-y) * line τ r (x-Arc.step n) (-y) false := by
    have h : choose r (-y) = -choose r y := by cases r <;> simp [choose]
    simp [mark,Arc.tail_even,line,shade,h]
  unfold mixed sample
  simp only [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (fun b => (Measurable.tsum (a b)).aemeasurable),tsum_fintype,Fintype.sum_bool]
  simp_rw [fun b => lintegral_tsum (μ:=volume.restrict Arc.band)
    (fun n => (a b n).aemeasurable)]
  rw [ENNReal.tsum_mul_left,two_mul]
  refine congrArg (· + _) (tsum_congr fun n => ?_)
  simp_rw [t]
  exact reverse_band (fun y => mark τ r y * line τ r (x-Arc.step n) y false)

end Melt
end HH
