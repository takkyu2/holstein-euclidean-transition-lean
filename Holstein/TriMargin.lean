module

public import Holstein.TriWalls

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

def opposite (w : ℝ) (a : Color) := if w > 0 then a ≠ .sc else a = .sc
def strain (w : ℝ) (a : Color) : ℝ := if opposite w a then 1 else 0
def excess {d N L : ℕ} [NeZero L] (w : ℝ) (z : Config d N L) :=
  ∑ i, strain w (z i).1

theorem strain_signal (w : ℝ) (a : Color) :
    w * signal a + |w| * strain w a = max w 0 := by
  rcases lt_or_ge 0 w with h|h
  · rw [abs_of_pos h,max_eq_left h.le]
    by_cases e : a = .sc <;> simp [signal,strain,opposite,h,e]
  · rw [abs_of_nonpos h,max_eq_right h]
    by_cases e : a = .sc <;> simp [signal,strain,opposite,not_lt.mpr h,e]

omit [NeZero N] in
theorem excess_cost (a : Small c E) (g : u ∈ zone (32*c)) (h : v ∈ zone (32*c))
    (z : Config d N L) :
    (ensemble p E v).energy univ z - (ensemble p E u).energy univ z +
      |v-u| * excess (v-u) z ≤ size (Z8.Box d L) * (max (v-u) 0 + tolerance c*|v-u|) := by
  have k (i) : v*signal (z i).1 + E v (shiftSite i z) -
      (u*signal (z i).1 + E u (shiftSite i z)) + |v-u| * strain (v-u) (z i).1 ≤
      max (v-u) 0 + tolerance c*|v-u| := by
    linarith only [strain_signal (v-u) (z i).1,(abs_le.mp (a.diff v h u g (shiftSite i z))).2]
  have j := sum_le_sum (s:=univ) fun i _ => k i
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at j
  simp only [Wall.Model.energy,full_inner,expense,links,bodies,ensemble,shiftSite,add_zero,excess,size,
    sub_sub_sub_cancel_right,sum_add_distrib,← mul_sum]
  rw [mul_add (Fintype.card (Z8.Box d L):ℝ)]
  exact j

end Tri
end HH
