module

public import Holstein.GlowRadial

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Glow

open Period Z8
variable {d L R r : ℕ} {x y z : Sites d L} {i j : Fin d}

def cap (x : ℝ) := (max x 0)^2

theorem cap_upper (x y : ℝ) :
    cap (x+y) ≤ cap x + 2*(max x 0)*y + y^2 := by
  have z (x) : cap x ≤ x^2 := by
    unfold cap
    rcases le_total x 0 with a|a
    · rw [max_eq_right a];simpa using sq_nonneg x
    rw [max_eq_left a]
  rcases le_total 0 x with h|h
  · unfold cap
    rw [max_eq_left h]
    exact (z _).trans_eq (by ring)
  by_cases i : x+y ≤ 0
  · unfold cap
    rw [max_eq_right i,max_eq_right h]
    linarith [sq_nonneg y]
  unfold cap
  rw [max_eq_left (by linarith : 0 ≤ x+y),max_eq_right h]
  linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ x+y)
    (show x+y ≤ y by linarith) 2]

theorem cap_step (x t : ℝ) :
    cap (x+(-2*t-1)) + cap (x+(2*t-1)) - 2*cap x ≤
      -4*(max x 0)+8*t^2+2 := by
  linarith only [cap_upper x (-2*t-1),cap_upper x (2*t-1)]

def hill (R : ℕ) (y x : Sites d L) := cap ((R:ℝ)^2 - radial x y)

theorem hill_nonneg (R : ℕ) (x y : Sites d L) : 0 ≤ hill R y x := sq_nonneg _

theorem edge_zero (a : R ≤ sep x y) : hill R y x = 0 := by
  have q := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) R)
    (Nat.cast_le.mpr a) 2
  simp [hill,cap,max_eq_right (sub_nonpos.mpr (q.trans (sep_sq x y)))]

end Glow
end HH
