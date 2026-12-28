module

public import Holstein.RingHarmonic
public import Holstein.LogGeometry

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


open Gauge

theorem total_fee (x : Box 2 L) (R : ℕ) (u : ℝ) :
    ∑ i, ringFee R u (sep i x) ≤ 32*u^2*(1+log ((R:ℝ)+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_upper R) (by positivity))
  rw [Finset.mul_sum]
  unfold ringFee
  rw [ring_sum x R (fun r => (2*u/((r:ℝ)+1))^2)]
  exact sum_le_sum fun r _ => (mul_le_mul_of_nonneg_right
    (show ((shell x r).card:ℝ) ≤ 8*((r:ℝ)+1) by exact_mod_cast shell_count x r)
    (sq_nonneg _)).trans_eq (by field_simp;ring)

theorem volt_row (h : 3 ≤ L) (x : Box d L) (R : ℕ) (u : ℝ) (i : Index d m L) :
    ∑ j, wire d m L (i,j) * Gauge.slope (volt x R u) (i,j)^2 ≤
      (2*(d:ℝ))*ringFee R u (sep i.1 x) := by
  simp only [wire,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [graph_sum h,Fintype.sum_sum_type]
  have a (j : Fin m) : Gauge.slope (volt x R u) (i,i+offset (.inl j)) = 0 := by
    simp [Gauge.slope,volt,offset,left,right]
  simp only [a,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add]
  refine (sum_le_sum (g:=fun _ => ringFee R u (sep i.1 x)) ?_).trans_eq ?_
  · intro s _
    apply square_price h x _ _ _ u
    exact ((wire_pos _ _).mpr ⟨.inr s,rfl⟩).ne'
  simp [nsmul_eq_mul,mul_comm (d:ℝ) 2]

theorem volt_cost (h : 3 ≤ L) (x : Box 2 L) (R : ℕ) (u : ℝ) (m : ℕ) [NeZero m] :
    Gauge.cost (wire 2 m L) (volt x R u) ≤ 128*m*u^2*(1+log ((R:ℝ)+1)) := by
  rw [Gauge.cost,Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => volt_row h x R u i).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (total_fee x R u)
    (by positivity)) (by positivity)) ?_
  push_cast
  exact le_of_eq (by ring)

end Z8
end HH
