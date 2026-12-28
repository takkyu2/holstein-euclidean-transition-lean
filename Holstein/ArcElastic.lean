module

public import Holstein.ArcCentre

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem centre_even (ht : 0 < τ) (x : ℝ) : centre τ (-x) = centre τ x := by
  refine tendsto_nhds_unique (to_centre ht _) ((to_centre ht x).congr' (Eventually.of_forall ?_))
  intro n
  dsimp
  unfold free
  rw [flip_mass (boltz (pit τ x n))]
  apply congrArg Neg.neg
  apply congrArg Real.log
  apply congrArg mass
  funext y
  unfold boltz pit lock
  rw [G_even,wall_even]
  ring_nf

theorem tilt_core (ht : 0 < τ) (x y : ℝ) :
    core τ y ≤ exp (strength τ/2*x^2-strength τ/2*y^2+
      strength τ*radius*|y-x|) * core τ x := by
  unfold core
  rw [← integral_const_mul]
  apply setIntegral_mono_on (core_int _ _) ((core_int _ _).const_mul _) measurableSet_Icc
  intro a ha
  have p : |(y-x)*a| ≤ |y-x| * radius := by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (abs_le.mpr ha) (abs_nonneg _)
  have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans p) (strength_pos ht).le
  rw [fibre,fibre,heat,heat,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by rw [← Real.exp_add,Real.exp_le_exp];linarith only [h]) (exp_pos _).le

theorem tilt_energy (ht : 0 < τ) (x y : ℝ) :
    centre τ x - strength τ/2*x^2 - (centre τ y - strength τ/2*y^2) ≤
      strength τ*radius*|y-x| := by
  have h := Real.log_le_log (core_pos τ y) (tilt_core ht x y)
  rw [Real.log_mul (exp_pos _).ne' (core_pos τ x).ne', Real.log_exp] at h
  unfold centre;linarith only [h]

end Arc
end HH
