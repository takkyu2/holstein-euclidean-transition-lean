module

public import Holstein.PlaneRatio

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {d L : ℕ} [NeZero L] {q : ℝ}

/-- A one-sided geometric sum, with the origin omitted. -/
theorem axis_tail (a : 0 < q) (n : ℕ) :
    ∑ k ∈ range n, exp (-((k+1:ℕ):ℝ)/q) ≤ q := by
  let f (k : ℕ) := exp (-(k:ℝ)/q)
  have step (k : ℕ) : f (k+1) ≤ q * (f k - f (k+1)) := by
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (1/q)) (exp_pos (-((k+1:ℕ):ℝ)/q)).le
    rw [← exp_add,show 1/q + -((k+1:ℕ):ℝ)/q = -(k:ℝ)/q by push_cast;ring] at t
    have s : f (k+1)/q ≤ f k - f (k+1) := by
      dsimp only [f]
      rw [add_mul,one_mul,one_div,← div_eq_inv_mul] at t
      exact le_sub_iff_add_le.mpr t
    rw [mul_comm]
    exact (div_le_iff₀ a).mp s
  refine (sum_le_sum (s:=range n) fun k _ => step k).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub']
  apply mul_le_of_le_one_right a.le
  have z : f 0 = 1 := by simp [f]
  exact (sub_le_self _ (exp_pos _).le).trans_eq z

theorem axis_total (a : 0 < q) (x : Fin L) :
    ∑ y, exp (-(wrap (x-y):ℝ)/q) ≤ 1+2*q := by
  rw [show (∑ y, exp (-(wrap (x-y):ℝ)/q)) = ∑ y : Fin L, exp (-(wrap y:ℝ)/q) from
    Equiv.sum_comp (Equiv.subLeft x) (fun y => exp (-(wrap y:ℝ)/q))]
  let f (k : ℕ) := exp (-(k:ℝ)/q)
  change ∑ y : Fin L, f (min y.val (L-y.val)) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun k => f (min k (L-k)))]
  have p (k : ℕ) : 0 ≤ f k := (exp_pos _).le
  have i : ∑ k ∈ range L, f k ≤ q + 1 := by
    have e := Finset.sum_range_succ' f L
    rw [Finset.sum_range_succ,show f 0 = 1 by simp [f]] at e
    exact (le_add_of_nonneg_right (p L)).trans (e.trans_le (add_le_add_left (axis_tail a L) 1))
  have j : ∑ k ∈ range L, f (L-k) ≤ q := by
    refine le_trans ?_ (axis_tail a L)
    change _ ≤ ∑ k ∈ range L, f (k+1)
    rw [← sum_range_reflect]
    exact sum_le_sum fun k h => by
      have := mem_range.mp h
      exact le_of_eq (congrArg f (by omega))
  refine le_trans (b:=∑ k ∈ range L, (f k + f (L-k))) ?_ ?_
  · apply sum_le_sum
    intro k _
    rcases le_total k (L-k) with h|h
    · rw [min_eq_left h];exact le_add_of_nonneg_right (p _)
    rw [min_eq_right h];exact le_add_of_nonneg_left (p _)
  rw [sum_add_distrib]
  linarith only [i,j]

end Z8
end HH
