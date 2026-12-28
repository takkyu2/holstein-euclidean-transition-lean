module

public import Holstein.CurrentC

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {f : ℂ → ℂ}

def onReal (f : ℂ → ℂ) (x : ℝ) := (f x).re

def action (f : ℂ → ℂ) (x : ℝ) := -log (onReal f x)
def curvature (f : ℂ → ℂ) := deriv (deriv (action f)) 0

theorem along_real (a : Differentiable ℂ f) (x : ℝ) :
    HasDerivAt (onReal f) (onReal (deriv f) x) x :=
  (a (x:ℂ)).hasDerivAt.real_of_complex

theorem flat (a : Differentiable ℂ f) (even : ∀ z, f (-z) = f z) :
    onReal (deriv f) 0 = 0 := by
  have i : - (0:ℝ) = 0 := by simp
  have g := along_real a (-(0:ℝ))
  have p := g.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have h : (onReal f ∘ (fun x : ℝ => -x)) = onReal f := by
    funext y; simp [onReal,even]
  change HasDerivAt (onReal f ∘ (fun x : ℝ => -x)) _ _ at p
  rw [h,i] at p
  linarith only [p.unique (along_real a 0)]

theorem second (a : Differentiable ℂ f) (even : ∀ z, f (-z) = f z) (p : onReal f 0 ≠ 0) :
    HasDerivAt (deriv (action f)) (-(onReal (deriv (deriv f)) 0 / onReal f 0)) 0 := by
  have e := ((along_real a.deriv 0).div (along_real a 0) p).neg
  rw [flat a even,zero_mul,sub_zero,sq,mul_div_mul_right _ _ p] at e
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [(along_real a 0).continuousAt.eventually_ne p] with x q
  exact ((along_real a x).log q).neg.deriv

theorem curvature_limit {g : ℕ → ℂ → ℂ}
    (d : ∀ k, Differentiable ℂ (g k)) (e : ∀ k z, g k (-z) = g k z)
    (a : Differentiable ℂ f) (even : ∀ z, f (-z) = f z) (p : onReal f 0 ≠ 0)
    (h : TendstoLocallyUniformlyOn g f atTop Set.univ) :
    Tendsto (fun k => curvature (g k)) atTop (𝓝 (curvature f)) := by
  have y : Tendsto (fun k => onReal (g k) 0) atTop (𝓝 (onReal f 0)) :=
    (Complex.continuous_re.tendsto _).comp (h.tendsto_at (Set.mem_univ (0:ℂ)))
  have x : Tendsto (fun k => onReal (deriv (deriv (g k))) 0)
      atTop (𝓝 (onReal (deriv (deriv f)) 0)) :=
    (Complex.continuous_re.tendsto _).comp ((derivatives d h 2).tendsto_at (Set.mem_univ (0:ℂ)))
  rw [curvature,(second a even p).deriv]
  refine (x.div y p).neg.congr' ?_
  filter_upwards [y.eventually_ne p] with k i using (second (d k) (e k) i).deriv.symm

end Product
end HH
