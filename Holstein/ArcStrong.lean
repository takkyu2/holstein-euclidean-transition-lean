module

public import Holstein.ArcWall

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem wall_even (x : ℝ) : wall (-x) = wall x := by simp [wall,rise]

theorem wall_slope (h : 3*radius ≤ max |x| |y|) :
    ((x-y)/2)^2 ≤ 4*(wall x + wall y - 2*wall ((x+y)/2)) := by
  by_cases t : |(x+y)/2| ≤ radius
  · rw [show wall ((x+y)/2) = 0 by rw [wall,rise,max_eq_right (sub_nonpos.mpr t)];norm_num]
    have l : |(x-y)/2| ≤ max |x| |y| := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [abs_sub x y,le_max_left |x| |y|,le_max_right |x| |y|]
    unfold wall
    rcases max_choice |x| |y| with j|j
    · have a : |(x-y)/2| ≤ 2*rise x := by linarith only [h,j,l,radius_pos,rise_dom x]
      have v := pow_le_pow_left₀ (abs_nonneg _) a 2
      rw [sq_abs] at v;linarith only [v,sq_nonneg (rise y)]
    have a : |(x-y)/2| ≤ 2*rise y := by linarith only [h,j,l,radius_pos,rise_dom y]
    have v := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs] at v;linarith only [v,sq_nonneg (rise x)]
  rw [abs_le,not_and_or] at t
  rcases t with t|t
  · have r := wall_tilt (x:=-x) (y:=-y) (by linarith)
    rw [← neg_add,neg_div,wall_even,wall_even,wall_even] at r
    linarith only [r,wall_low x y]
  linarith only [wall_tilt (x:=x) (y:=y) (by linarith),wall_low x y]

end Arc
end HH
