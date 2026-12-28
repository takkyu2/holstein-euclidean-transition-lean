module

public import Holstein.WickHinge

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

variable {x y z t s h : ℝ}

def rounder (x : ℝ) := (2/π) * (hinge (x-π/4) - hinge (x-3*π/4))

def curve (x : ℝ) := x - rounder x + rounder (-x)

theorem low (b : x ≤ π/4) : rounder x = 0 := by
  rw [rounder,hinge_flat (sub_nonpos.mpr b),hinge_flat (by linarith [pi_pos])]
  ring

theorem high (b : 3*π/4 ≤ x) : rounder x = 2*x - π := by
  rw [rounder,hinge_rise (by linarith [pi_pos]),hinge_rise (by linarith)]
  field_simp; ring

theorem middle (b : |x| ≤ π/4) : curve x = x := by
  rw [curve,low (abs_le.mp b).2,low (by linarith [(abs_le.mp b).1])]; ring

theorem right (b : 3*π/4 ≤ x) : curve x = π-x := by
  rw [curve,high b,low (by linarith [pi_pos])];ring

theorem left (b : x ≤ -(3*π/4)) : curve x = -π-x := by
  rw [curve,low (by linarith [pi_pos]),high (by linarith)];ring

theorem odd (x : ℝ) : curve (-x) = -curve x := by rw [curve,curve,neg_neg];ring

theorem bound : |2/π| ≤ 1 := by
  rw [abs_of_pos (by positivity)]
  exact (div_le_one pi_pos).mpr two_le_pi

end Wick
end HH
