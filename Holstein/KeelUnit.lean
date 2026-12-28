module

public import Holstein.KeelBudget

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period
variable {ρ₀ : Option Bool} {c : ℝ} {S : Trial ρ₀}

theorem growth (n : ℕ) (l : 12 ≤ n) : 3*(n:ℝ)^2 ≤ Grove.unit n := by
  induction n, l using Nat.le_induction with
  | base => norm_num [Grove.unit]
  | succ n h ih =>
    rw [Grove.unit_next,Nat.cast_add,Nat.cast_one]
    have i : 12 ≤ (n:ℝ) := by exact_mod_cast h
    nlinarith only [ih,i,sq_nonneg ((n:ℝ)-1)]

theorem lower_level (c : ℝ) : √c ≤ (level c : ℝ) := Nat.le_ceil _

theorem upper_level (c : ℝ) : (level c : ℝ) ≤ √c + 1 :=
  (Nat.ceil_lt_add_one (sqrt_nonneg c)).le

theorem grow_level : Tendsto (fun c : ℝ => (level c : ℝ)) atTop atTop :=
  tendsto_atTop_mono lower_level Real.tendsto_sqrt_atTop

theorem grow_rate : Tendsto (fun c : ℝ => Trunk.rate (level c)) atTop atTop := by
  refine tendsto_atTop_mono (fun c => ?_) grow_level
  unfold Trunk.rate
  linarith only [Nat.cast_nonneg (α:=ℝ) (level c)]

theorem small_rate (M : ℝ) (a : 0 ≤ M) :
    ∀ᶠ c : ℝ in atTop, M*Trunk.rate (level c) ≤ c := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (2000000000*M))] with c h i j
  unfold Trunk.rate
  nlinarith only [Real.sq_sqrt h,mul_le_mul_of_nonneg_left (upper_level c) a,
    mul_le_mul_of_nonneg_left i a,mul_le_mul_of_nonneg_right j (sqrt_nonneg c)]

end Keel
end HH
