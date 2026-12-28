module

public import Holstein.DrumSignal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

theorem overlap (h : 2*c - (a+b) ≤ 3/20*r) :
    (√(exp a) - √(exp b))^2 ≤ exp a + exp b - (2 - 3/20*r) * exp c := by
  have q (u) : √(exp u) = exp (u/2) := by
    convert Real.sqrt_sq (exp_pos (u/2)).le using 2
    rw [sq,← Real.exp_add,add_halves]
  rw [sub_sq,sq_sqrt (exp_pos _).le,sq_sqrt (exp_pos _).le,q,q,
    mul_assoc 2,← Real.exp_add]
  have t := mul_le_mul_of_nonneg_right (add_one_le_exp (a/2+b/2-c)) (exp_pos c).le
  rw [← Real.exp_add,sub_add_cancel] at t
  linarith only [t,mul_le_mul_of_nonneg_right h (exp_pos c).le]

theorem gap_cost (p : 0 ≤ a) (q : 0 ≤ b) (t s : ℝ)
    (h : (√a-√b)^2 ≤ c) :
    t * |a-b| * s ≤ 9/100*t^2*(a*s^2+b*s^2) + 50/9*c := by
  have e : |a-b| = |√a-√b| * (√a+√b) := by
    rw [← abs_of_nonneg (show 0 ≤ √a+√b by positivity),← abs_mul,mul_comm,← sq_sub_sq,
      sq_sqrt p,sq_sqrt q]
  have i : (√a+√b)^2 ≤ 2*(a+b) := by
    linarith only [sq_nonneg (√a-√b),sq_sqrt p,sq_sqrt q]
  have j := sq_nonneg (3/10*t*(√a+√b)*s - 10/3*|√a-√b|)
  have o : |√a-√b|^2 ≤ c := by rwa [sq_abs]
  rw [e]
  linarith only [j,o,mul_le_mul_of_nonneg_left i (mul_nonneg (sq_nonneg t) (sq_nonneg s))]

theorem change_cost (p : 0 ≤ a) (q : 0 ≤ b) (h : (√a-√b)^2 ≤ c)
    {z : ℂ} (u v : ℝ) (d : ‖spin u - spin v‖^2 ≤ r/500) (t : ℝ) :
    |t| * ‖a • (spin u*z) - b • (spin v*z)‖ ≤
      t^2/10*(a*‖z‖^2 + b*‖z‖^2) + 50/9*c + r/20*b := by
  have i := gap_cost p q |t| ‖z‖ h
  rw [sq_abs] at i
  have e : a • (spin u*z) - b • (spin v*z) =
      (a-b) • (spin u*z) + b • ((spin u-spin v)*z) := by
    rw [sub_smul,sub_mul,smul_sub];abel
  rw [e]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (abs_nonneg _)).trans ?_
  rw [norm_smul,norm_smul,norm_mul,norm_mul,spin_norm,one_mul,
    Real.norm_eq_abs,Real.norm_of_nonneg q]
  have j := mul_nonneg q (sq_nonneg (|t| * ‖z‖/10-5*‖spin u-spin v‖))
  have o := mul_nonneg p (mul_nonneg (sq_nonneg t) (sq_nonneg ‖z‖))
  have y := mul_le_mul_of_nonneg_left d q
  rw [sub_sq,div_pow,mul_pow,sq_abs] at j
  linarith only [j,o,y,i]

end Drum
end HH
