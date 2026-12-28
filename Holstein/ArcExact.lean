module

public import Holstein.ArcSubst

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def strength (τ : ℝ) := τ^2 * α
def heat (τ x y : ℝ) := exp (-strength τ/2*(x-y)^2)
def fibre (τ x y : ℝ) := exp (-(τ^2)*G y)*heat τ x y

theorem phase_cost (ht : 0 < τ) (x y : ℝ) :
    |rate (x+y/τ)*(1/τ)| * fibre τ x (phase τ x y) =
      exp (-(τ^2)*cost x)/τ * amp τ x y := by
  rw [abs_of_pos (mul_pos (rate_pos _) (one_div_pos.mpr ht)),fibre,heat,strength,phase,G,left,
    ← Real.exp_add,show -(τ^2)*rest (x+y/τ)+ -(τ^2*α)/2*(x-tilt (x+y/τ))^2 =
      -(τ^2)*cost x+ -(τ^2)*gap x (y/τ) by
        linarith only [congrArg (fun z => τ^2*z) (tangent x (y/τ))],
    Real.exp_add,amp,fac]
  ring

theorem integral_fibre (ht : 0 < τ) (x : ℝ) :
    mass (fibre τ x) = exp (-(τ^2)*cost x)/τ * total τ x := by
  rw [subst_mass (phase_der τ x) (phase_bij ht x),total,mass,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (phase_cost ht x))

theorem exact_cosine (ht : 0 < τ) (x : ℝ) :
    exp (-(τ^2)*cost x) =
      exp (-correct τ x) * (τ * mass (fibre τ x)) := by
  rw [integral_fibre ht,correct,Real.exp_neg (log _),Real.exp_log (amp_pos ht x)]
  have e := amp_pos ht x
  field_simp

end Arc
end HH
