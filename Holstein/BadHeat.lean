module

public import Holstein.SectorZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Flow

open Matrix Heat

variable {β : ℝ}

theorem one_tag (hb : 4 ≤ β) (K : ℕ) :
    ∑ a : Tag K, exp (-(β/2)*price a) ≤ exp (4*exp (-β/4)) := by
  let z := exp (-β/4)
  have hz : 0 < z := exp_pos _
  have h : z ≤ 1/2 := by
    unfold z
    rw [neg_div,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (β/4)])
  have g : GeomBound (β/2) (1+2*z) := by
    have a : exp (-(β/2)) ≤ z := exp_le_exp.mpr (by linarith)
    refine ⟨by linarith,by linarith,?_⟩
    nlinarith
  let f := fun i : Ph K => exp (-(β/2)*(i.val:ℝ))
  have e : ∑ a : Tag K, exp (-(β/2)*price a) = (1+z)*∑ i, f i := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [price,ite_true,Bool.false_eq_true,ite_false,add_zero,f]
    rw [mul_add,exp_add,show -(β/2)*(1/2) = -β/4 by ring]
    unfold z
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left (oscillator_Z g K) (by linarith : 0 ≤ 1+z)).trans ?_
  refine le_trans ?_ (add_one_le_exp (4*z))
  nlinarith

theorem all_tags (hb : 4 ≤ β) (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    ∑ a : Tags X K, exp (-(β/2)*priceAll a) ≤ exp (4*exp (-β/4)*vol X) := by
  simp only [priceAll,Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : Site X => Tag K) (fun _ i => exp (-(β/2)*price i))]
  have h : (∏ _ : Site X, exp (4*exp (-β/4))) = exp (4*exp (-β/4)*vol X) := by
    rw [← Real.exp_sum,sum_const_univ,size_sites,vol,mul_comm]
  rw [← h,prod_const,prod_const]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (one_tag hb K) _

end Flow
end HH
