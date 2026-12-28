module

public import Holstein.PeriodKinetic

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d L m K : ℕ} [NeZero m] [NeZero L]


variable (R : Trial ρ₀) [NeZero R.m]

def refH (R : Trial ρ₀) [NeZero R.m] (d L : ℕ) [NeZero L] :=
  HH.ham R.K (Z8.wire d R.m L) R.t (Z8.field R.m R.t (R.D.h R.m))

omit [NeZero R.m] in
theorem mu : Z8.field R.m R.t (R.D.h R.m) = R.t^2 * R.h := by
  simp only [Z8.field,Z8.scale,Trial.h,fieldAt,size,Fintype.card_fin]
  ring

theorem transported (h : 3 ≤ L) (d : ℕ) :
    rel (change (arrange d R.m L)) (refH R d L) =
      body R (streets d L) (physical d R.m L) := by
  rw [refH,HH.ham,rel_minus,rel_minus,rel_scale,rel_scale,tran R h,body]
  have b : rel (change (arrange d R.m L)) (diagonal (energy (K:=R.K))) =
      diagonal Transition.cost := by
    rw [rel_diagonal]
    exact congrArg diagonal (funext fun s => cost_name (arrange d R.m L) s)
  rw [b,mu,mul_smul,rel_diagonal]
  congr 2
  ext s t
  rw [Matrix.smul_apply,smul_eq_mul,diagonal_apply,diagonal_apply]
  have j := bias_name (arrange d R.m L) R.h (K:=R.K) s
  split
  · exact j
  rw [mul_zero]

end Period
end HH
