module

public import Holstein.SplitJensen

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}


variable (p : Gap L D)
include p

def price (D t b : ℝ) := b * rate D * t

theorem exterior_bound {u : Vec I} {r₀ : ℝ} (b : 2 ≤ r₀) (i : I) :
    (remVec L u i)^2 * exp (-r₀*L.E i) ≤
      exp (-(r₀/4)) * ((u i)^2 * exp (-L.E i)) := by
  by_cases h : i ∈ Set.range L.e
  · obtain ⟨j,rfl⟩ := h
    have e : remVec L u (L.e j) = 0 := congrFun (rem_low L u) j
    rw [e,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  rw [remVec,Pi.sub_apply,spread_off _ h,sub_zero,mul_left_comm (exp _),
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.exp_le_exp.mpr (by
    linarith [p.high i h,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (p.high i h))])

theorem high_sum {U : Op I} (h : Ortho U) {r : ℝ} (q : 2 ≤ r) :
    ∑ j, ∑ i, (remVec L (U j) i)^2 * exp (-r*L.E i) ≤
      exp (-(r/4)) * ∑ i, exp (-L.E i) := by
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun i _ => (sum_le_sum fun j _ => exterior_bound p (u:=U j) q i).trans_eq ?_
  have m : ∑ j, (U j i)^2 = 1 := h.T.mass_eq i
  rw [← Finset.mul_sum,← Finset.sum_mul,m,one_mul]

end Schur
end HH
