module

public import Holstein.GlowStep
public import Holstein.GlowTest

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} [NeZero L] {x y z : Sites d L} {i j : Fin d}

def pair (F : Sites d L → ℝ) (x : Sites d L) (i : Fin d) :=
  F (x+Period.shift i) + F (x-Period.shift i) - 2*F x

def lap (F : Sites d L → ℝ) (x) := ∑ i, pair F x i

theorem bump (h : 4 ≤ L) (g : 4*(sep x y+1) < L) (R : ℕ) (i : Fin d) :
    pair (hill R y) x i ≤
      -4*max ((R:ℝ)^2-radial x y) 0 + 8*(sep x y:ℝ)^2 + 2 := by
  let u := (R:ℝ)^2-radial x y
  have s := radial_step h g i
  have t := radial_back h g i
  have a : (R:ℝ)^2-radial (x+Period.shift i) y = u+(-2*axis x y i-1) := by
    unfold u;linarith only [s]
  have b : (R:ℝ)^2-radial (x-Period.shift i) y = u+(2*axis x y i-1) := by
    unfold u;linarith only [t]
  have j := pow_le_pow_left₀ (abs_nonneg _) (axis_le x y i) 2
  rw [sq_abs] at j
  simp only [pair,hill,a,b]
  exact (cap_step u _).trans (by unfold u;linarith only [j])

theorem beyond (h : 3 ≤ L) (g : R < sep x y) (i : Fin d) :
    pair (hill R y) x i = 0 := by
  have u := (sep_step h x y i).2
  have v := (sep_step h (x-Period.shift i) y i).1
  change sep x y ≤ sep (x+Period.shift i) y + 1 at u
  change sep (x-Period.shift i+Period.shift i) y ≤ _ at v
  rw [sub_add_cancel] at v
  rw [pair,edge_zero (by omega : R ≤ sep (x+Period.shift i) y),
    edge_zero (by omega : R ≤ sep (x-Period.shift i) y),edge_zero g.le]
  norm_num

end Glow
end HH
