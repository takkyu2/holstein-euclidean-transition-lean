module

public import Holstein.WardRow
public import Holstein.WardDefect
public import Holstein.WardSum

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period Z8
variable {d L : ℕ} [NeZero L] (h : 4 ≤ L) (b : d ≤ 3)
    {Q : (Roads d L → ℝ) → ℝ} (a : Form Q) (r : Invariant Q) {M : ℝ}
    (l : 0 ≤ M) (e : ∀ i j, |entry Q i j| ≤ M * exp (-(sep i.1 j.1:ℝ)/4))
    {F : Roads d L → ℝ} {u : ℝ} (p : Flat F u)


include h b a r l e p
theorem row_bound (i : Roads d L) :
    |∑ j, F j * entry Q i j| ≤ M * (u+toll L) * (capacity*d) := by
  have w : 0 ≤ u+toll L := by unfold toll; have := p.1; positivity
  let G := potential F i.1
  rw [← sub_zero (∑ j, F j * entry Q i j),← row i a r G,← Finset.sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs ..) (le_trans
    (b:=∑ j : Roads d L, M * (u+toll L) * radiusCost (sep i.1 j.1)) ?_ ?_)
  · refine sum_le_sum fun j _ => ?_
    rw [← sub_mul,abs_mul,mul_assoc]
    have g := defect h F i.1 j u p
    refine le_trans (mul_le_mul_of_nonneg_left (e i j) (abs_nonneg _)) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left g l
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg l w)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm capacity]
  exact mul_le_mul_of_nonneg_left (sum_kernel i.1 b) (Nat.cast_nonneg _)

end Ward
end HH
