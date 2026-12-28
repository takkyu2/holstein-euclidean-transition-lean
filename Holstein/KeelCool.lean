module

public import Holstein.KeelUnit
public import Holstein.MeltRule

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {c : ℝ} {S : Trial ρ₀}

def Frost (c : ℝ) :=
  10000000*Trunk.rate (level c) ≤ c ∧
  ∀ τ, 0 < τ → 2*c/9 ≤ τ^2 → τ^2 ≤ 2*c → Melt.Rule (level c) τ

theorem broad (h : 0 ≤ c) (b : 12 ≤ (level c:ℝ)) :
    3*c ≤ Grove.unit (level c) := by
  apply le_trans _ (growth _ (by exact_mod_cast b))
  exact mul_le_mul_of_nonneg_left ((Real.sq_sqrt h).symm.trans_le
    (pow_le_pow_left₀ (sqrt_nonneg _) (lower_level _) 2)) (by norm_num)

theorem extra_fare {A : ℝ} (a : 0 < A) :
    ∀ᶠ c : ℝ in atTop, ∀ τ : ℝ, 2*c/9 ≤ τ^2 →
      2*π*(A*exp (-Arc.fare*τ^2)) ≤ exp (-5000*Trunk.rate (level c)) := by
  have f := Arc.fare_pos
  filter_upwards [small_rate (50000/Arc.fare) (by positivity),
    grow_rate.eventually (eventually_ge_atTop (log (2*π*A)))] with c u v τ h
  have g : 50000*Trunk.rate (level c) ≤ c*Arc.fare := by
    rw [div_mul_eq_mul_div,div_le_iff₀ f] at u
    exact u
  rw [← mul_assoc,← Real.exp_log (show 0 < 2*π*A by positivity),← Real.exp_add,Real.exp_le_exp]
  linarith only [v,g,mul_le_mul_of_nonneg_left h f.le,Trunk.rate_min (level c)]

end Keel
end HH
