module

public import Holstein.GaugeChange

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}
    {e : Edge X} {x y : Basis X K} {w : Edge X → ℝ} {t μ β : ℝ}


def height (p : Site X → ℝ) (x : Basis X K) := ∑ i, p i * charge (x i)
def slope (p : Site X → ℝ) (e : Edge X) := p (left e) - p (right e)

theorem single_step {i j : Ion K} (h : par i = -par j) :
    charge i - charge j = 1 ∨ charge i - charge j = -1 := by
  rcases i with ⟨⟨i,a⟩,u⟩
  rcases j with ⟨⟨j,b⟩,v⟩
  cases i <;> cases j <;> cases a <;> cases b <;> simp [charge,par,sign] at h ⊢ <;> norm_num at h

theorem closes (p : Site X → ℝ) (h : JW e (hop K) x y ≠ 0) :
    height p x - height p y = slope p e ∨ height p x - height p y = -slope p e := by
  obtain ⟨q,r⟩ := JW_ne h
  obtain ⟨b,_,d⟩ := hop_info r
  have f : ({left e,right e} : Finset (Site X)) ⊆ univ := subset_univ _
  have l : height p x - height p y =
      (p (left e)*charge (x (left e)) - p (left e)*charge (y (left e))) +
        (p (right e)*charge (x (right e)) - p (right e)*charge (y (right e))) := by
    rw [height,height,← Finset.sum_sub_distrib,← sum_subset f,sum_pair (lr _ _)]
    intro i _ a
    simp only [mem_insert,mem_singleton,not_or] at a
    rw [← congrFun q i,put_off a,sub_self]
  simp only [pairCharge,view] at d
  rw [l,← mul_sub,← mul_sub,show charge (x (right e))-charge (y (right e)) =
    -(charge (x (left e))-charge (y (left e))) by linarith only [d]]
  rcases single_step b with g|g <;> simp only [view] at g <;>
    simp [g,slope,sub_eq_add_neg,add_comm]

end Gauge
end HH
