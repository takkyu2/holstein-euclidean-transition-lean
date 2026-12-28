module

public import Holstein.MixedCells
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator
namespace HH
namespace Product

variable {R : Type} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem powers {x y : R} {a : ℝ} (h : ‖x‖ ≤ a) (i : ‖y‖ ≤ a) (m : 1 ≤ a)
    (n : ℕ) : ‖x^n - y^n‖ ≤ n*‖x-y‖*a^n := by
  have p := (norm_nonneg _).trans h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x-y^n*y = (x^n-y^n)*x + y^n*(x-y) by noncomm_ring]
    refine (norm_add_le ..).trans ?_
    have g := (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) (by positivity))
    have t := (norm_pow_le y n).trans (pow_le_pow_left₀ (norm_nonneg _) i n)
    have k := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right t (norm_nonneg (x-y)))
    rw [pow_succ,Nat.cast_succ]
    linarith only [g,k,le_mul_of_one_le_right
      (show 0 ≤ a^n*‖x-y‖ by positivity) m]

def step (n : ℕ) := (n:ℝ)⁻¹

theorem steps : Tendsto step atTop (𝓝[≠] 0) :=
  (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
    (nhdsWithin_mono _ (fun _ h => (show 0 < (_:ℝ) from h).ne'))

omit [NormOneClass R] [CompleteSpace R] in
theorem increment {f : ℝ → R} {a : R} (h : HasDerivAt f a 0) (p : f 0 = 1) :
    Tendsto (fun n : ℕ => (n:ℝ) • (f (step n) - 1)) atTop (𝓝 a) := by
  simpa only [Function.comp_def,zero_add,p,step,inv_inv] using
    ((hasDerivAt_iff_tendsto_slope_zero.mp h).comp steps)

omit [CompleteSpace R] in
theorem control {f : ℝ → R} {a : R} (h : HasDerivAt f a 0) (p : f 0 = 1) :
    ∀ᶠ n in atTop, ‖f (step n)‖ ≤ exp ((‖a‖+1)*step n) := by
  filter_upwards [(increment h p).norm.eventually_lt_const (lt_add_one _),
    eventually_gt_atTop 0] with n g i
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at g
  have u : ‖f (step n)-1‖ ≤ (‖a‖+1)*step n := by
    rw [step,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact g.le
  have t := norm_sub_norm_le (f (step n)) 1
  rw [norm_one] at t
  linarith only [u,t,add_one_le_exp ((‖a‖+1)*step n)]

omit [NormOneClass R] in
theorem starts (a : R) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • a)) a 0 := by
  simpa using hasDerivAt_exp_smul_const a (0:ℝ)

end Product
end HH
