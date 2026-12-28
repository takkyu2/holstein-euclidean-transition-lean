module

public import Holstein.ArcPeriod

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem fibre_int (ht : 0 < τ) (x : ℝ) : Integrable (fibre τ x) := by
  by_contra h
  have j := integral_fibre ht x
  rw [mass,integral_undef h] at j
  exact (mul_pos (div_pos (exp_pos _) ht) (amp_pos ht x)).ne j

theorem shift_sum (ht : 0 < τ) (x : ℝ) :
    HasSum (fun n : ℤ => ∫ y in band, fibre τ (x-step n) y) (mass (fibre τ x)) := by
  have j := arc_sum (fibre_int ht x)
  have h (n : ℤ) (y : ℝ) : fibre τ x (y+step n) = fibre τ (x-step n) y := by
    rw [fibre,fibre,G_step,heat,heat,show x-(y+step n) = x-step n-y by ring]
  simp_rw [h] at j
  exact j

theorem circle_size : 2 ≤ π := by
  have w := from_rate Real.hasDerivAt_sin abs_cos_le_one 0 (π/2)
  rw [Real.sin_pi_div_two,Real.sin_zero,sub_zero,sub_zero,abs_one,abs_of_pos (by positivity : 0 < π/2)] at w
  linarith

theorem contained : inside ⊆ band := by
  have a : radius < π := by unfold radius;linarith [circle_size]
  exact fun _ h => ⟨(neg_lt_neg a).trans_le h.1,h.2.trans a.le⟩

theorem bit (τ x y : ℝ) :
    fibre τ x y = inside.indicator (fibre τ x) y +
      core τ 0*(tail τ y*exp (-wet τ y x)) := by
  classical
  by_cases w : y ∈ inside
  · rw [Set.indicator_of_mem w,tail,ite_eq_left w,zero_mul,mul_zero,add_zero]
  rw [Set.indicator_of_notMem w,tail,ite_eq_right w,zero_add,← mul_assoc,mul_div_cancel₀ _ (core_pos _ _).ne',
    fibre,heat,wet,neg_mul,neg_div,neg_mul]

theorem tail_int (τ x : ℝ) : IntegrableOn (fun y => tail τ y*exp (-wet τ y x)) band := by
  have p : IntegrableOn (fibre τ x) band := (fibre_cont τ x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  unfold IntegrableOn at p ⊢
  convert (p.sub (p.indicator (show MeasurableSet inside from measurableSet_Icc))).div_const (core τ 0) using 1
  funext y
  rw [Pi.sub_apply,eq_div_iff (core_pos τ 0).ne']
  linarith only [bit τ x y]

end Arc
end HH
