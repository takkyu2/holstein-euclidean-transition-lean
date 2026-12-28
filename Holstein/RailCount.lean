module

public import Holstein.RailProduct

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk

theorem sum_nat : ∑' n : ℕ, pos (-(n:ℝ)) ≤ 2 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  unfold pos
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact (ENNReal.ofReal_le_ofReal (geo n)).trans (by norm_num)

theorem sum_int : ∑' i : ℤ, pos (-(i.natAbs:ℝ)) ≤ 4 := by
  let f : ℤ → Bool × ℕ := fun i => (decide (0 ≤ i),i.natAbs)
  have e : Function.Injective f := by
    intro i j t
    simp [f] at t
    omega
  refine (tsum_comp_le_tsum_of_injective e
    (fun p => pos (-(p.2:ℝ)))).trans ?_
  rw [tsum_prod',tsum_fintype,Fintype.sum_bool]
  exact (add_le_add sum_nat sum_nat).trans (by norm_num)

def size {α : Type} [Fintype α] (v : α → ℤ) := ∑ i, (v i).natAbs

theorem sum_size (α : Type) [Fintype α] :
    ∑' v : α → ℤ, pos (-(size v:ℝ)) ≤ 4^Fintype.card α := by
  simp only [size,Nat.cast_sum,← sum_neg_distrib,pos_sum]
  rw [expand (α:=α) (β:=ℤ) (fun _ i => pos (-(i.natAbs:ℝ)))]
  exact (prod_le_prod (fun _ _ => sum_int)).trans_eq (by simp)

theorem pos_nat (n : ℕ) : 4^n ≤ pos (2*n) := by
  have e : 4 ≤ pos 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,pos_add]
    have v : 2 ≤ pos 1 := by
      unfold pos
      norm_num
      linarith only [add_one_le_exp 1]
    exact (by norm_num : (4:ℝ≥0∞) ≤ 2*2).trans (mul_le_mul' v v)
  rw [mul_comm, pos, exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le]
  exact pow_le_pow_left' e _

end Rail
end HH
