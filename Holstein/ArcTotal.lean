module

public import Holstein.ArcMeasure

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem total_lip (ht : 0 < τ) (x y : ℝ) :
    |total τ y - total τ x| ≤ mass pad*|y-x| := by
  unfold total mass
  rw [← integral_sub (amp_den ht y).int (amp_den ht x).int]
  apply weigh ((amp_den ht y).int.sub (amp_den ht x).int)
  intro z
  have r := from_rate (f:=fun w => fac (τ^2) w (z/τ)) (g:=fun w => fac₁ (τ^2) w (z/τ))
    (fun w => fac_der _ _ _) (fun w => fac₁_bound (sq_nonneg τ) w (z/τ)) x y
  rw [cancel ht] at r
  exact r

theorem total_quad (ht : 0 < τ) (x v : ℝ) :
    |total τ (x+v) + total τ (x-v) - 2*total τ x| ≤ 2*mass pad*v^2 := by
  have j := (amp_den ht (x+v)).int
  have l := (amp_den ht (x-v)).int
  have w := (amp_den ht x).int
  have u : Integrable (fun y => amp τ (x+v) y + amp τ (x-v) y) := j.add l
  unfold total mass
  rw [← integral_add j l,← integral_const_mul,← integral_sub u (w.const_mul 2),
    mul_assoc, mul_left_comm]
  apply weigh ((j.add l).sub (w.const_mul 2))
  intro z
  have r := from_two_rates (f:=fun w => fac (τ^2) w (z/τ)) (g:=fun w => fac₁ (τ^2) w (z/τ))
    (h:=fun w => fac₂ (τ^2) w (z/τ)) (fun w => fac_der _ _ _)
    (fun w => fac₁_der _ _ _) (fun w => fac₂_bound (sq_nonneg τ) w (z/τ)) x v
  rw [cancel ht,mul_assoc, mul_left_comm] at r
  exact r

end Arc
end HH
