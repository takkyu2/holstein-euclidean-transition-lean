module

public import Holstein.WardEdge

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {e : Edge X} {x y : Basis X K} (p : Site X → ℝ)
variable (F G : Edge X → ℝ) (s : ℂ)


variable (w : Edge X → ℝ) (t μ β : ℝ)

theorem gauge (h : gradient p F G w) (K : ℕ) :
    cutFlux w t μ β G K s = cutFlux w t μ β F K s := by
  let D : COp (Basis X K) := diagonal (scale p s)
  have y : generator K w t μ β (peierls G s) * D =
      D * generator K w t μ β (peierls F s) := by
    ext x z
    simp only [D,mul_diagonal,diagonal_mul,generator,shiftC,Matrix.add_apply,
      Matrix.smul_apply,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      total_motion p F G s h]
    by_cases a : x=z
    · rw [a,mul_comm (scale p s z) (diagonalC _ z z),
        mul_comm (scale p s z) (complexify _ z z)]
    simp [diagonalC,a,complexify]
  rw [cutFlux,cutFlux,cutZ,cutZ,Matrix.one_mul,Matrix.one_mul]
  refine sum_congr rfl fun i _ => ?_
  have j := congrArg (fun A : COp (Basis X K) => A i i) (heat_pass y)
  simp only [D,mul_diagonal,diagonal_mul] at j
  rw [mul_comm (scale p s i)] at j
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) j

theorem flux (h : gradient p F G w) :
    crystalZ w t μ β G = crystalZ w t μ β F := by
  funext a
  exact congrArg (limUnder atTop) (funext fun K => gauge p F G a w t μ β h K)

end Ward
end HH
