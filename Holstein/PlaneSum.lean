module

public import Holstein.PlanarDecay

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


theorem shell_price (x : Box 2 L) (r : ℕ) (h : r ≤ L) (q : u ≤ 1) :
    (shell x r).card * envelope2 u r ≤ 8 * ((L:ℝ)+1) * envelope2 u L := by
  refine (mul_le_mul_of_nonneg_right
    (show ((shell x r).card:ℝ) ≤ 8*((r:ℝ)+1) by exact_mod_cast shell_count x r)
    (by unfold envelope2; positivity)).trans ?_
  have a := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ r+1)
    (by exact_mod_cast Nat.add_le_add_right h 1 : (r:ℝ)+1 ≤ L+1)
    (by linarith : 0 ≤ -u+1)
  rw [Real.rpow_add_one (by positivity),Real.rpow_add_one (by positivity)] at a
  unfold envelope2
  linarith only [mul_le_mul_of_nonneg_left a (exp_pos u).le]

theorem box_price (x : Box 2 L) (q : u ≤ 1) :
    ∑ y, envelope2 u (sep y x) ≤ 32*envelope2 u L * size (Box 2 L) := by
  have p := ring_sum x L (envelope2 u)
  simp only [ite_eq_left (sep_bound _ _)] at p
  rw [p]
  refine (sum_le_sum fun r b => shell_price x r (Nat.le_of_lt_succ (mem_range.mp b)) q).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  have t : size (Box 2 L) = (L:ℝ)^2 := by simp [size,Box]
  have y : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  rw [t]
  have c : ((L:ℝ)+1)^2 ≤ (2*(L:ℝ))^2 := by gcongr;linarith
  linarith only [mul_le_mul_of_nonneg_right c
    (show 0 ≤ envelope2 u L by unfold envelope2; positivity)]

end Z8
end HH
