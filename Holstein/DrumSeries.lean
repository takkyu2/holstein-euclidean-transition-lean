module

public import Holstein.DrumPerturb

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

theorem small_exp (h : |t| ≤ 1/100) (a : 0 ≤ s) :
    1 + t + 7/20*t^2 - 21/20*s ≤ exp (t-s) := by
  obtain ⟨i,j⟩ := abs_le.mp h
  have c : 1+t/2+t^2/16 ≤ exp (t/2) := by
    have w := pow_le_pow_left₀ (show 0 ≤ t/4 + 1 by linarith) (add_one_le_exp (t/4)) 2
    rw [sq (exp _),← Real.exp_add,show t/4+t/4=t/2 by ring] at w
    linarith
  have d : 1+t+7/20*t^2 ≤ exp t := by
    have w := pow_le_pow_left₀ (show 0 ≤ 1+t/2+t^2/16 by nlinarith [sq_nonneg t]) c 2
    rw [sq (exp _),← Real.exp_add,add_halves] at w
    linarith only [w,mul_nonneg (sub_nonneg.mpr i) (sq_nonneg t),sq_nonneg (t^2),sq_nonneg t]
  have u : exp t ≤ 21/20 := by
    have w := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at w
    linarith only [w,mul_le_mul_of_nonneg_right j (exp_pos t).le,(exp_pos t)]
  rw [sub_eq_add_neg t s,Real.exp_add]
  linarith only [d,mul_le_mul_of_nonneg_right u a,
    mul_le_mul_of_nonneg_left (add_one_le_exp (-s)) (exp_pos t).le]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Cap.power (a : Cap f r) : Cap (fun x => (f x)^2) (r^2) := by
  simpa only [Real.norm_eq_abs,sq_abs] using a.sq

def seed (f g : E → ℝ) (t : ℝ) (x : E) := t*f x - t^2/10 * g x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem seed_cap (a : Cap f r) (b : Cap g s) (t : ℝ) :
    Cap (seed f g t) (‖t‖*r+‖t^2/10‖*s) := by
  refine ⟨(continuous_const.mul a.cont).sub (continuous_const.mul b.cont),
    fun x => (norm_sub_le ..).trans ?_⟩
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (a.le x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (b.le x) (norm_nonneg _))

theorem rise (p : Ready l U) (a : Cap f r) (b : Cap g s) (d : ∀ y, 0 ≤ g y)
    (z : avg l U f x = 0) (w : |t| * r ≤ 1/100) :
    1 + 7/20*t^2*avg l U (fun y => (f y)^2) x - 21/200*t^2*avg l U g x ≤
      avg l U (fun y => exp (seed f g t y)) x := by
  have := p.prob x
  let F (y : E) := 1 + t*f y + 7/20*t^2*(f y)^2 - 21/200*t^2*g y
  have i := (integrable_const (μ:=law l U x) (1:ℝ)).add ((a.int p x).const_mul t)
  have j := (a.power.int p x).const_mul (7/20*t^2)
  have k := (b.int p x).const_mul (21/200*t^2)
  have e : avg l U F x =
      1 + 7/20*t^2*avg l U (fun y => (f y)^2) x - 21/200*t^2*avg l U g x := by
    unfold avg F
    erw [integral_sub (i.add j) k,integral_add i j,integral_add (integrable_const _)
      ((a.int p x).const_mul t)]
    unfold avg at z
    simp only [integral_const_mul,z,mul_zero,add_zero,integral_const,probReal_univ,one_smul]
  rw [← e]
  refine integral_mono ((i.add j).sub k) ((seed_cap a b t).ex.int p x) (fun y => ?_)
  have m : |t*f y| ≤ 1/100 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (a.le y) (abs_nonneg t)).trans w
  have h := small_exp m (mul_nonneg (show 0 ≤ t^2/10 by positivity) (d y))
  unfold F seed
  linarith only [h]

end Drum
end HH
