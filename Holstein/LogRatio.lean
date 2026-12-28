module

public import Holstein.GasPos

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Gas

open Wall

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : Net V) {A B C D : Finset V} {i j : V}
open scoped Classical

namespace Net

variable {w w' : Finset V → ℝ}

theorem log_top {a b t : ℝ} (u : 0 < a) (v : 0 < b) (p : a ≤ t) (q : b ≤ t) :
    |a-b| ≤ t*|log a-log b| := by
  have e (x y : ℝ) (s : 0 < x) (r : 0 < y) : x-y ≤ x*(log x-log y) := by
    have k := log_le_sub_one_of_pos (div_pos r s)
    rw [log_div r.ne' s.ne',le_sub_iff_add_le,le_div_iff₀ s] at k
    linarith only [k]
  refine abs_le.mpr ⟨?_,?_⟩
  · have w := mul_le_mul_of_nonneg_left (neg_le_abs (log a-log b)) v.le
    linarith only [e b a v u,w,mul_le_mul_of_nonneg_right q (abs_nonneg (log a-log b))]
  · exact (e a b u v).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) u.le).trans
      (mul_le_mul_of_nonneg_right p (abs_nonneg _)))

theorem log_bottom {a b : ℝ} (u : 1/2 ≤ a) (v : 1/2 ≤ b) :
    |log a-log b| ≤ 2*|a-b| := by
  have e (x y : ℝ) (s : 1/2 ≤ x) (r : 1/2 ≤ y) :
      log x-log y ≤ 2 * |x-y| := by
    have h : 0 < x := by linarith
    have k : 0 < y := by linarith
    rw [← log_div h.ne' k.ne']
    refine (log_le_sub_one_of_pos (div_pos h k)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ k]
    linarith only [mul_le_mul_of_nonneg_left r (abs_nonneg (x-y)),le_abs_self (x-y)]
  have w := e b a v u
  rw [abs_sub_comm b a] at w
  exact abs_le.mpr ⟨by linarith only [w],e a b u v⟩

theorem bounded (h : G.Light w) (i : V) (A : Finset V) :
    1/2 ≤ ratio w i A := by linarith only [(abs_le.mp ((G.healthy h A).2 i)).1]

theorem safe (h : G.Light w) (i : V) (A : Finset V) :
    |price w i A| ≤ 1 := by
  have b := log_bottom (G.bounded h i A) (show (1:ℝ)/2 ≤ 1 by norm_num)
  rw [log_one,sub_zero] at b
  unfold price
  linarith only [b,(G.healthy h A).2 i]

end Net

end Gas
end HH
