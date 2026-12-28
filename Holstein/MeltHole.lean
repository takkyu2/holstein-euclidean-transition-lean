module

public import Holstein.MeltCosine

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Melt

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea
open Mode
variable {τ k x y z : ℝ}

def emptyMass (τ : ℝ) := 2 * ENNReal.ofReal (√(π/(Arc.strength τ/2)))

theorem empty_pos (h : 0 < Arc.strength τ) : 0 < emptyMass τ := by
  unfold emptyMass
  positivity

theorem empty_finite (τ : ℝ) : emptyMass τ ≠ ⊤ :=
  ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top

theorem empty (h : 0 < Arc.strength τ) (x : ℝ) :
    mixed τ hole x = emptyMass τ := by
  let f := fun y : ℝ => Rail.pos (-quad τ (y-x))
  have q (n : ℤ) (y : ℝ) :
      mark τ hole y * line τ hole (x-Arc.step n) y false = f (y+Arc.step n) := by
    simp [mark,line,well,extra,shade,choose,quad,f]
    congr 1
    ring
  have u : Measurable f := by unfold f Rail.pos quad;fun_prop
  rw [both_signs]
  simp_rw [q]
  rw [← lintegral_tsum (f:=fun n y => f (y+Arc.step n))
    (fun n => (u.comp (show Continuous fun y : ℝ => y+Arc.step n by fun_prop).measurable).aemeasurable),
    ← Sea.roll f u]
  have v : ∫⁻ y, f y = ∫⁻ y : ℝ, Rail.pos (-(Arc.strength τ/2)*y^2) := by
    simp only [f,quad,neg_mul,sub_eq_add_neg]
    exact lintegral_add_right_eq_self (fun y => Rail.pos (-(Arc.strength τ/2*y^2))) (-x)
  rw [v,emptyMass,← integral_gaussian,ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul_sq (by positivity : 0 < Arc.strength τ/2))
    (Eventually.of_forall fun _ => (exp_pos _).le)]
  rfl

end Melt
end HH
