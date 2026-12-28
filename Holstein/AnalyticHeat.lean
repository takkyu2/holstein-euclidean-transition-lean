module

public import Holstein.MaskForm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem schwarz_heat {f : ℂ → ℂ} (d : Differentiable ℂ f) {R M : ℝ}
    (r : 1 < R) (h : ∀ z, ‖z‖ < R → ‖f z‖ ≤ M) :
    ‖f 1 - f 0‖ ≤ 2*M / R := by
  have g : Set.MapsTo f (Metric.ball 0 R) (Metric.closedBall (f 0) (2*M)) := by
    intro x a
    rw [Metric.mem_ball,dist_zero_right] at a
    rw [Metric.mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (h x a) (h 0 (by simpa using zero_lt_one.trans r)))
  simpa [dist_eq_norm] using Complex.dist_le_div_mul_dist_of_mapsTo_ball d.differentiableOn g
    (z:=1) (by simpa [Metric.mem_ball] using r)

theorem heat_diff (A : COp I) {f : ℂ → COp I} (d : Differentiable ℂ f) :
    Differentiable ℂ (fun z => trace (A * NormedSpace.exp (f z))) := by
  have e : Differentiable ℂ (NormedSpace.exp : COp I → COp I) :=
    fun x => (NormedSpace.exp_analytic (𝕂:=ℂ) x).differentiableAt
  exact (traceLinearMap I ℂ ℂ).toContinuousLinearMap.differentiable.comp
    ((differentiable_const A).mul (e.comp d))

theorem affine_estimate [Nonempty I] (E : I → ℝ) {A B T : COp I} (p : UnitBound A)
    {R a : ℝ} (r : 1 < R)
    (h : ∀ z : ℂ, ‖z‖ < R → ∀ v,
      form (B+z • T) v ≤ -(∑ i, E i * ‖v i‖^2) + a * squares v) :
    ‖trace (A * NormedSpace.exp (B+T)) - trace (A * NormedSpace.exp B)‖ ≤
      2*(exp a * traceZ E 1) / R := by
  have e : Differentiable ℂ (fun z : ℂ => B+z • T) := by fun_prop
  simpa only [one_smul,zero_smul,add_zero] using schwarz_heat (heat_diff A e) r
    (fun z h' => trace_bound E p (h z h'))

theorem euler_limit [Nonempty I] (A : COp I) :
    Tendsto (fun n => (1 + step n • A)^n) atTop (𝓝 (NormedSpace.exp A)) := by
  apply limit (f:=fun t : ℝ => 1+t • A)
  · simpa using ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add 1
  · simp

theorem heat_pass [Nonempty I] [Nonempty J] {A : COp I} {B : COp J} {U : Matrix I J ℂ}
    (h : A * U = U * B) : NormedSpace.exp A * U = U * NormedSpace.exp B := by
  have f : Continuous (fun x : COp I => x * U) := by fun_prop
  have g : Continuous (fun x : COp J => U * x) := by fun_prop
  have t (s : ℝ) : (1 + s • A) * U = U * (1 + s • B) := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,h]
  have p (s : ℝ) (n : ℕ) : (1+s • A)^n * U = U * (1+s • B)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,t,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  exact tendsto_nhds_unique ((f.tendsto _).comp (euler_limit A))
    (((g.tendsto _).comp (euler_limit B)).congr (fun n => (p (step n) n).symm))

end Product
end HH
