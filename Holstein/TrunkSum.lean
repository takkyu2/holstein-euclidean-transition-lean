module

public import Holstein.TrunkCard

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L]

theorem geo (n : ℕ) : ∑ i ∈ range n, exp (-(i:ℝ)) ≤ 2 := by
  have h : 1/2 ≤ 1-exp (-1) := by
    rw [exp_neg]
    have t := one_div_le_one_div_of_le (show (0:ℝ)<2 by norm_num)
      (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
    rw [one_div] at t
    linarith only [t]
  have e (i : ℕ) : exp (-(i:ℝ)) = exp (-1)^i := by rw [← exp_nat_mul];congr 1;ring
  simp_rw [e]
  have g := mul_le_mul_of_nonneg_left h
    (show 0 ≤ ∑ i ∈ range n, exp (-1)^i by positivity)
  rw [← neg_sub (exp _) 1,mul_neg,geom_sum_mul] at g
  linarith only [g,pow_nonneg (exp_pos (-1)).le n]

theorem sum_grade {ι : Type} (A : Finset ι) (v : ι → ℕ) (k : ℕ)
    (p : ∀ n, (A.filter fun x => v x = n).card ≤ 2^(k*n)) :
    ∑ x ∈ A, exp (-(((k:ℝ)+1)*v x)) ≤ 2 := by
  have h : ∀ x ∈ A, v x ∈ range (A.sup v + 1) :=
    fun _ e => mem_range.mpr (Nat.lt_succ_of_le (le_sup e))
  rw [← sum_fiberwise_of_maps_to (g:=v) h]
  refine le_trans (sum_le_sum fun i _ => ?_) (geo _)
  rw [sum_congr rfl (g:=fun _ => exp (-(((k:ℝ)+1)*i)))
    (fun _ a => by rw [(mem_filter.mp a).2]),sum_const,nsmul_eq_mul]
  have e : ((A.filter fun x => v x = i).card:ℝ) ≤ exp 1^(k*i) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith only [add_one_le_exp (1:ℝ)] : 2 ≤ exp 1) _)
    exact_mod_cast p i
  refine (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_add,Nat.cast_mul];congr 1;ring

theorem ticket_sum (t : d ≤ 3) (x : Sites d L) :
    ∑ A ∈ univ.filter (fun A : Finset (Sites d L) => x ∈ A), exp (-(4097*(ticket x A:ℝ))) ≤ 2 := by
  have h := sum_grade (univ.filter fun A : Finset (Sites d L) => x ∈ A) (ticket x) 4096
    (fun n => (card_le_card (fun _ e => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp (mem_filter.mp e).1).2,(mem_filter.mp e).2.le⟩)).trans
      (ticket_count t x n))
  norm_num at h
  exact h

end Trunk
end HH
