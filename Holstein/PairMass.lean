module

public import Holstein.PairSummation

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {d L : ℕ} [NeZero L]

theorem distance_mass (a : 0 < d) (x : Box d L) :
    ∑ y, exp (-(sep x y:ℝ)/4) ≤ (1 + 8*d:ℝ)^d := by
  let q := 4 * (d:ℝ)
  have v : 0 < q := by unfold q; positivity
  let f (i : Fin d) (y : Fin L) := exp (-(wrap (x i-y):ℝ)/q)
  refine le_trans (b:=∑ y : Box d L, ∏ i, f i (y i)) ?_ ?_
  · refine sum_le_sum fun y _ => ?_
    unfold f
    rw [← Real.exp_sum]
    refine exp_le_exp.mpr ?_
    have l : (∑ _i : Fin d, -(sep x y:ℝ)/q) = -(sep x y:ℝ)/4 := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      unfold q
      have b : 0 < (d:ℝ) := by positivity
      field_simp
    rw [← l]
    refine sum_le_sum fun i _ => div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr ?_)) v.le
    exact Finset.le_sup (f:=fun i => wrap (x i-y i)) (mem_univ i)
  rw [← Fintype.prod_sum f]
  refine le_trans (b:=∏ _i : Fin d, (1+2*q)) ?_ ?_
  · unfold f
    gcongr with i
    exact axis_total v (x i)
  rw [prod_const,card_univ,Fintype.card_fin,show 1+2*q = 1+8*d by unfold q; ring]

end Z8
end HH
