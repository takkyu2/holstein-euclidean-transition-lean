module

public import Holstein.WardShell

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period Z8
variable {d L : ℕ} [NeZero L] (h : 4 ≤ L)
    (F : Roads d L → ℝ) (x : Sites d L) (j : Roads d L) (u : ℝ)


def capacity := (8:ℝ) * 65^4 * 17

theorem sum_kernel (b : d ≤ 3) : ∑ y, radiusCost (sep x y) ≤ capacity := by
  let a := exp (-1/16)
  have w : 1-a ≥ 1/17 := by
    unfold a
    rw [neg_div,exp_neg]
    have e : (exp (1/16))⁻¹ ≤ 16/17 := by
      rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (1/16)]
    linarith
  have g : ∑ r ∈ range (L+1), a^r ≤ 17 := by
    have p : 0 ≤ a := (exp_pos _).le
    have q := mul_le_mul_of_nonneg_left w (show 0 ≤ ∑ r ∈ range (L+1), a^r by positivity)
    rw [← neg_sub a 1,mul_neg,geom_sum_mul] at q
    linarith [pow_nonneg p (L+1)]
  have f : ∀ y ∈ univ, sep x y ∈ range (L+1) :=
    fun y _ => mem_range.mpr (Nat.lt_succ_of_le (sep_bound x y))
  rw [← sum_fiberwise_of_maps_to (g:=fun y => sep x y) f]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 8*65^4))
  rw [Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [sum_congr rfl (g:=fun _ => radiusCost r)
    (fun _ t => congrArg radiusCost (mem_filter.mp t).2),sum_const,nsmul_eq_mul]
  rw [show a^r = exp (-(r:ℝ)/16) by unfold a; rw [← exp_nat_mul];congr 1;ring]
  exact layer_bound x b r

end Ward
end HH
