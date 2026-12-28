module

public import Holstein.InternalWeight

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Layer

open Matrix Heat Flow Macro

variable {d m L : ℕ} [NeZero m] [NeZero L]
    {β t h c : ℝ}

open Z8

theorem links_bound (d m : ℕ) [NeZero m] (a : 3 ≤ L) (h : ℝ) :
    Bnd (Flow.spin (intra d m L) h - Flow.spin (wire d m L) h)
      (vol (Index d m L) * (6*(d:ℝ))) := by
  rw [Flow.spin,Flow.spin,sub_sub_sub_cancel_right,neg_sub_neg,← sum_sub_distrib]
  simp only [← sub_smul]
  refine (Bnd.sum (g:=fun e => |wire d m L e ^ 2 - intra d m L e ^ 2| * 6)
    (fun e _ => (Transport.gain_bnd.bond' e).smul _)).mono ?_
  rw [← Finset.sum_mul,Fintype.sum_prod_type]
  simp only [total_extra a,sum_const,card_univ,nsmul_eq_mul,vol,size]
  exact le_of_eq (by ring)

theorem log_difference {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {A B : Op I}
    (ha : Aᵀ = A) (hb : Bᵀ = B) {r : ℝ} (g : Bnd (B-A) r) (p : 0 < β) :
    |logZ A β - logZ B β| ≤ β*r := by
  rw [abs_sub_le_iff]
  constructor
  · refine perturb ha hb β β _ fun v h => ?_
    have k := g.expect v
    rw [ev_sub,h,mul_one] at k
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) k) p.le
  · refine perturb hb ha β β _ fun v h => ?_
    have k := g.expect v
    rw [ev_sub,h,mul_one,abs_sub_comm] at k
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) k) p.le

theorem links_price (d m : ℕ) [NeZero m] (a : 3 ≤ L) (H : ℝ) (p : 0 < β) :
    |logZ (Flow.spin (wire d m L) H) β / vol (Index d m L) -
      logZ (EndTrace.completeCell (Fin m) H) β / (2*m)| ≤ β*(6*(d:ℝ)) := by
  have k := log_difference (spin_sym ..) (spin_sym ..) (links_bound d m a H) p
  rw [spin_intra,free_islands] at k
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have v := vol_pos (Index d m L)
  have u : vol (Index d m L) = 2*m*size (Z8.Box d L) := by
    simp only [vol,size,Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  apply le_of_mul_le_mul_right _ v
  conv_lhs => rhs; rw [← abs_of_pos v]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ v.ne',u,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [u] at k
  simpa only [mul_assoc,mul_comm,mul_left_comm] using k

end Layer
end HH
