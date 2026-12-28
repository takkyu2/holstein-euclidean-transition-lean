module

public import Holstein.JoinExponential

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]


def stat (β : ℝ) (F : COp I) (H : Op I) :=
  trace (F * NormedSpace.exp ((-β) • complexify H))

theorem stat_pair (β : ℝ) (F : COp I) (G : COp J) (H : Op I) (K : Op J) :
    stat β (box F G) (apart H K) = stat β F H * stat β G K := by
  rw [stat,stat,stat,apart_exp,box_mul,box_trace]

theorem stat_rel (e : I ≃ J) (β : ℝ) (F : COp J) (H : Op J) :
    stat β F H = stat β (rel e F) (rel e H) := by
  rw [stat,stat,rel_heat e,rel_scale];rfl

theorem stat_scale (β : ℝ) (c : ℂ) (F : COp I) (H : Op I) :
    stat β (c • F) H = c * stat β F H := by
  rw [stat,Matrix.smul_mul,trace_smul,smul_eq_mul,stat]

end Join
end HH
