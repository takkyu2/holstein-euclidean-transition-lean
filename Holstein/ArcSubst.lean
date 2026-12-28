module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Holstein.ArcUntilt
public import Holstein.ArcCorrect

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem subst_mass (d : ∀ x, HasDerivAt f (g x) x)
    (p : Function.Bijective f) (h : ℝ → ℝ) :
    mass h = ∫ x, |g x| * h (f x) := by
  have w := integral_image_eq_integral_abs_deriv_smul (f:=f) (f':=g) MeasurableSet.univ
    (fun x _ => (d x).hasDerivWithinAt) p.1.injOn h
  rw [Set.image_univ,p.2.range_eq, setIntegral_univ,setIntegral_univ] at w
  exact w

theorem flip_mass (f : ℝ → ℝ) : mass f = mass (fun x => f (-x)) := by
  have e := subst_mass (f:=fun (y : ℝ) => -y) (g:=fun _ => -1)
    (fun x => (hasDerivAt_id' x).neg) (neg_involutive.bijective) f
  simp only [abs_neg,abs_one,one_mul] at e
  exact e

def phase (τ x y : ℝ) := tilt (x+y/τ)

theorem phase_bij (ht : 0 < τ) (x : ℝ) : Function.Bijective (phase τ x) := by
  constructor
  · exact fun i j h => (div_left_inj₀ ht.ne').mp (add_left_cancel (tilt_inc.injective h))
  intro y
  refine ⟨(untilt y-x)*τ,?_⟩
  unfold phase
  rw [mul_div_cancel_right₀ _ ht.ne',add_sub_cancel,right]

theorem phase_der (τ x y : ℝ) :
    HasDerivAt (phase τ x) (rate (x+y/τ)*(1/τ)) y :=
  (tilt_der _).comp y (((hasDerivAt_id' y).div_const τ).const_add x)

end Arc
end HH
