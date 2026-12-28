module

public import Holstein.Chernoff

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator
namespace HH
namespace Product

variable {R : Type} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R] [NormedAlgebra ℚ R]

theorem limit {f : ℝ → R} {a : R} (h : HasDerivAt f a 0) (p : f 0 = 1) :
    Tendsto (fun n => f (step n)^n) atTop (𝓝 (NormedSpace.exp a)) := by
  let g := fun t : ℝ => NormedSpace.exp (t • a)
  have e : g 0 = 1 := by simp [g]
  have t := (increment h p).sub (increment (starts a) e)
  simp only [← smul_sub,sub_sub_sub_cancel_right,sub_self] at t
  have z := (t.norm.mul_const (exp (‖a‖+1)))
  rw [norm_zero,zero_mul] at z
  have g' (n : ℕ) (l : 0 < n) : (n:ℝ)*step n = 1 :=
    mul_inv_cancel₀ (by positivity)
  have y (n : ℕ) (l : 0 < n) : g (step n)^n = NormedSpace.exp a := by
    unfold g
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,g' n l,one_smul]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,control h p,control (starts a) e,
    z.eventually_lt_const hε] with n hn l q b
  have d : 0 ≤ step n := by unfold step;positivity
  have r := powers l q (Real.one_le_exp (by positivity)) n
  rw [← Real.exp_nat_mul,mul_left_comm _ (‖a‖+1),g' _ hn,mul_one] at r
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at b
  rw [dist_eq_norm,← y n hn]
  exact r.trans_lt b

theorem split_limit (a b : R) :
    Tendsto (fun n => (NormedSpace.exp (step n • a)*NormedSpace.exp (step n • b))^n)
      atTop (𝓝 (NormedSpace.exp (a+b))) := by
  apply limit (f:=fun t : ℝ => NormedSpace.exp (t • a)*NormedSpace.exp (t • b))
  · have t := (starts a).mul (starts b)
    simp at t
    exact t
  · simp

end Product
end HH
