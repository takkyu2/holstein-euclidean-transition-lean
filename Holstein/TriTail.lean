module

public import Holstein.TriSelect

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Tri

open Wall Wall.Model Phase Macro Bridge

variable {c H x y : ℝ} {s : Cell.Spin}
variable {d N L : ℕ} [NeZero L] [NeZero N]
variable {E : Correction d N L} {u v : ℝ}
variable (p : Meeting c H x y s)

open scoped Classical

theorem law_price (E : Correction d N L) (u : ℝ) (z : Config d N L) :
    (law p E u).w z =
      exp ((ensemble p E u).energy univ z - size (Z8.Box d L)*(ensemble p E u).pressure) := by
  have l := normZ_pos ((ensemble p E u).energy univ) (available d N L)
  rw [Wall.Model.pressure,mul_div_cancel₀ _ (size_pos _).ne',exp_sub,exp_log l]
  simp [law,boltz,share]

theorem exponential_tail (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (b : Favor p E u v) (r : ℝ) :
    (law p E v).prob (fun z => size (Z8.Box d L)*(5*tolerance c+r) ≤ excess (v-u) z) ≤
      exp (-(size (Z8.Box d L))*r*|v-u|) := by
  rw [Dist.prob_formula]
  refine le_trans (sum_le_sum (g:=fun z => exp (-(size (Z8.Box d L))*r*|v-u|)*(law p E u).w z)
    ?_) (by rw [← mul_sum,Dist.total,mul_one])
  intro z _
  split
  · next e =>
      rw [law_price,law_price,← exp_add,exp_le_exp]
      have l := mul_le_mul_of_nonneg_left e (abs_nonneg (v-u))
      have w := mul_lt_mul_of_pos_left b (size_pos (Z8.Box d L))
      linarith only [l,w,excess_cost p a g h z]
  exact mul_nonneg (exp_pos _).le (Dist.nn ..)

end Tri
end HH
