module

public import Holstein.GaugeHop

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {e : Edge X} {x y : Basis X K} {w : Edge X → ℝ} {t μ β : ℝ}


theorem remove_two (p : Site X → ℝ) (r : Site X) (h : loc r (pairOp K) x y ≠ 0) :
    height p y - height p x = 2*p r := by
  simp only [loc,embed,of_apply] at h
  split at h
  · next a =>
    simp only [pairOp,tensor,of_apply,unitM] at h
    split at h
    · next b =>
      rw [height,height,← Finset.sum_sub_distrib,sum_eq_single_of_mem r (mem_univ _)]
      · simp [charge,b.1,b.2,sign]; ring
      intro i _ g
      rw [← congrFun a i,Function.update_of_ne g,sub_self]
    simp at h
  exact (h rfl).elim

theorem route (p : Site X → ℝ) (i j : Site X)
    (h : ((loc i (pairOp K))ᵀ * loc j (pairOp K)) x y ≠ 0) :
    height p y - height p x = 2*(p j-p i) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨z,_,u⟩ := exists_ne_zero_of_sum_ne_zero h
  linarith only [remove_two p i (x:=z) (y:=x) (left_ne_zero_of_mul u),
    remove_two p j (x:=z) (y:=y) (right_ne_zero_of_mul u)]

end Gauge
end HH
