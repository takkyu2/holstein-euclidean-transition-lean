module

public import Holstein.CenterLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


def turn (a : Bool) (v : ℝ) := if a then v else -v
def place (x y : ℝ) (s : Cell.Spin) (a : Bool) (p : Point) :=
  let u := (zsum p - (x+y)) / jump x y s
  if a then u else 1-u
def origin (x y : ℝ) (s : Cell.Spin) (a : Bool) :=
  if a then (x+y) / jump x y s else -(x+y) / jump x y s - 1
def bad (x y : ℝ) (s : Cell.Spin) (a : Bool) (p : Point) := ramp (1-place x y s a p)
def good (x y : ℝ) (s : Cell.Spin) (a : Bool) (p : Point) :=
  ramp (2*place x y s a p-1)

theorem ramp_bounds (u : ℝ) : 0 ≤ ramp u ∧ ramp u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem ramp_zero {u : ℝ} (q : u ≤ 1/2) : ramp u = 0 := by
  rw [ramp,max_eq_left (by linarith),min_eq_right zero_le_one]

theorem place_cont (x y : ℝ) (s : Cell.Spin) (a : Bool) :
    Continuous (place x y s a) := by
  unfold place zsum
  cases a <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem good_cont (x y : ℝ) (s : Cell.Spin) (a : Bool) :
    Continuous (good x y s a) := by
  have := place_cont x y s a
  unfold good ramp
  fun_prop

theorem bad_cont (x y : ℝ) (s : Cell.Spin) (a : Bool) :
    Continuous (bad x y s a) := by
  have := place_cont x y s a
  unfold bad ramp
  fun_prop

variable {c H x y r : ℝ} {s : Cell.Spin} {h : ℕ → ℝ}

theorem exponent (x y : ℝ) (s : Cell.Spin) (a : Bool) (z : ℝ) (p : Point) :
    tiltZ (jump x y s) (turn a z) p = exp (z*(origin x y s a + place x y s a p)) := by
  rw [tiltZ]
  congr 1
  cases a <;> simp only [place,origin,turn,Bool.false_eq_true,↓reduceIte] <;> ring

theorem bad_over (x y : ℝ) (s : Cell.Spin) (a : Bool) {z : ℝ} (hz : 0 ≤ z) (p : Point) :
    shifted (jump x y s) (turn a z) (bad x y s a) p ≤
      exp (z*(origin x y s a+1/2)) := by
  rw [shifted,exponent]
  by_cases e : place x y s a p ≤ 1/2
  · exact (mul_le_of_le_one_right (exp_pos _).le (ramp_bounds _).2).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hz))
  rw [bad,ramp_zero (by linarith),mul_zero];exact (exp_pos _).le

theorem good_under (x y : ℝ) (s : Cell.Spin) (a : Bool) {z : ℝ} (hz : 0 ≤ z) (p : Point) :
    exp (z*(origin x y s a+3/4)) * good x y s a p ≤ tiltZ (jump x y s) (turn a z) p := by
  rw [exponent]
  by_cases e : 3/4 ≤ place x y s a p
  · exact (mul_le_of_le_one_right (exp_pos _).le (ramp_bounds _).2).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hz))
  rw [good,ramp_zero (by linarith),mul_zero];exact (exp_pos _).le

theorem colors_at (e : Meeting c H x y s) (a : Bool) :
    good x y s a (poleP x y) = (if a then 0 else 1) ∧
    good x y s a (poleM x y) = (if a then 0 else 1) ∧
    good x y s a (plane s) = (if a then 1 else 0) ∧
    bad x y s a (poleP x y) = (if a then 1 else 0) ∧
    bad x y s a (poleM x y) = (if a then 1 else 0) ∧
    bad x y s a (plane s) = (if a then 0 else 1) := by
  have w : zsum (poleP x y) = x+y := rfl
  have t : zsum (poleM x y) = x+y := add_comm ..
  have g : zsum (plane s) - (x+y) = jump x y s := by
    simp only [plane,zsum,jump,zc]; ring
  cases a <;> norm_num [bad,good,place,w,t,g,div_self e.jump_pos.ne',ramp]

end Macro
end HH
