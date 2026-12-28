module

public import Holstein.ArcBowl

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def rise (x : ℝ) := max (|x|-radius) 0
def wall (x : ℝ) := rise x ^ 2

theorem rise_pos (x : ℝ) : 0 ≤ rise x := le_max_right _ _
theorem rise_dom (x : ℝ) : |x|-radius ≤ rise x := le_max_left _ _

theorem wall_low (x y : ℝ) : 0 ≤ wall x + wall y - 2*wall ((x+y)/2) := by
  have p : rise ((x+y)/2) ≤ (rise x + rise y)/2 := by
    apply max_le
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [abs_add_le x y,rise_dom x,rise_dom y]
    · linarith only [rise_pos x,rise_pos y]
  unfold wall
  linarith only [pow_le_pow_left₀ (rise_pos _) p 2,sq_nonneg (rise x-rise y)]

theorem wall_tilt (h : radius ≤ (x+y)/2) :
    ((x-y)/2)^2 ≤ wall x + wall y - 2*wall ((x+y)/2) := by
  let m := (x+y)/2-radius
  have r : 0 ≤ m := sub_nonneg.mpr h
  have i (z : ℝ) : 2*m*(z-radius)-m^2 ≤ wall z := by
    have w : z-radius ≤ rise z := (sub_le_sub (le_abs_self z) le_rfl).trans (rise_dom z)
    unfold wall
    linarith only [mul_le_mul_of_nonneg_left w r,sq_nonneg (rise z-m)]
  have j (z : ℝ) (p : radius ≤ z) : wall z = (z-radius)^2 := by
    rw [wall,rise,abs_of_nonneg (radius_pos.le.trans p),max_eq_left (sub_nonneg.mpr p)]
  rw [j _ h]
  rcases le_total x y with e|e
  · have u := i x;unfold m at u
    rw [j y (by linarith)]
    linarith only [u]
  have u := i y;unfold m at u
  rw [j x (by linarith)]
  linarith only [u]

end Arc
end HH
