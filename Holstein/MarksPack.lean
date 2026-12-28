module

public import Holstein.MarksLocal
public import Holstein.MarksHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


def rotate (α : ℝ) (z : Sew.Tag) : Sew.Tag := {z with angle := z.angle + α}

def RealTilt (u : ℝ) (z : V → Sew.Tag) := ∀ v, (z v).tilt = u

variable (R : Trial ρ₀) (z : V → Sew.Tag) (i j : Space R V)

omit [DecidableEq V] in
theorem each :
    Sew.pad R z i j =
      ∏ v, sensor ((z v).selected R.m) R.t (Port.full R.m R.K R.D (z v).color (z v).tilt (z v).angle)
        (Period.split R V i v) (Period.split R V j v) := rfl

omit [DecidableEq V] in
theorem chars (u : ℂ) :
    (∏ v, character u (total (Period.split R V i v)-total (Period.split R V j v))) =
      character u (numberQ i-numberQ j) := by
  simp only [character,← Complex.exp_sum,← Finset.mul_sum,← Complex.ofReal_sum,
    sum_sub_distrib,number_eq]

omit [DecidableEq V] in
theorem adjoint {u : ℝ} (h : RealTilt u z) :
    conj (Sew.pad R z i j) = character ((u:ℂ)/R.m) (numberQ i-numberQ j) *
      Sew.pad R z j i := by
  simp only [each,map_prod,← chars,← prod_mul_distrib]
  exact prod_congr rfl fun v _ => by
    rw [h v,sensor_apply,sensor_apply,map_mul,Complex.conj_ofReal,local_star,gate_swap]
    ring

omit [DecidableEq V] in
theorem move (α : ℝ) :
    Sew.pad R (rotate α ∘ z) i j =
      character ((α:ℂ)*Complex.I/2) (numberQ i-numberQ j) * Sew.pad R z i j := by
  simp only [each,Function.comp_apply,rotate,Tag.selected,sensor_apply,local_angle,
    ← chars,← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  ring

end Marks
end HH
