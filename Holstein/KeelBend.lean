module

public import Holstein.KeelMaximum

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Product
variable {f : ℂ → ℂ} {a b : ℝ}

def arcValue (f : ℂ → ℂ) (a b : ℝ) (x : ℝ) :=
  onReal f x + x*x*(a*onReal f x - b*onReal f 0)

def arcD (f : ℂ → ℂ) (a b : ℝ) (x : ℝ) :=
  onReal (deriv f) x + ((x+x)*(a*onReal f x - b*onReal f 0) + x*x*(a*onReal (deriv f) x))

theorem arc_diff (d : Differentiable ℂ f) (a b x : ℝ) :
    HasDerivAt (arcValue f a b) (arcD f a b x) x := by
  have p := hasDerivAt_id' x
  have y := along_real d x
  have u := y.add ((p.mul p).mul ((y.const_mul a).sub_const (b*onReal f 0)))
  simpa only [one_mul,mul_one,Pi.add_apply,Pi.mul_apply] using! u

theorem arc_second (d : Differentiable ℂ f) (a b : ℝ) :
    HasDerivAt (deriv (arcValue f a b))
      (onReal (deriv (deriv f)) 0+2*(a*onReal f 0 - b*onReal f 0)) 0 := by
  rw [show deriv (arcValue f a b) = arcD f a b from funext fun x => (arc_diff d a b x).deriv]
  have p := hasDerivAt_id' (0:ℝ)
  have y := along_real d 0
  have g := along_real d.deriv 0
  have u := g.add (((p.add p).mul ((y.const_mul a).sub_const (b*onReal f 0))).add
    ((p.mul p).mul (g.const_mul a)))
  simpa only [one_add_one_eq_two,mul_zero,zero_mul,add_zero,Pi.add_apply,Pi.mul_apply] using! u

theorem bend (d : Differentiable ℂ f) (e : ∀ z, f (-z) = f z) (p : 0 < onReal f 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (1+t^2*a)*(2*onReal f t) ≤ (2+2*b*t^2)*onReal f 0) :
    2*(a-b) ≤ curvature f := by
  have z := maximum (fun t => (arc_diff d a b t).differentiableAt)
    (show ∀ᶠ t in 𝓝 0, arcValue f a b t ≤ arcValue f a b 0 by
      filter_upwards [h] with t v
      unfold arcValue
      linarith only [v]) (arc_second d a b)
  rw [curvature,(second d e p.ne').deriv,← neg_div,le_div_iff₀ p]
  linarith only [z]

end Keel
end HH
