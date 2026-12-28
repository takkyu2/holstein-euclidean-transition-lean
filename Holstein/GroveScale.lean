module

public import Holstein.GroveUpdate

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable {u : ℝ}

def outer (n : ℕ) : ℕ := 2^(1024*n)
def innerR (n : ℕ) : ℕ := 2^(800*n)
def count (n : ℕ) : ℕ := 6*n
def unit (n : ℕ) : ℝ := 2^n
def slack (n : ℕ) : ℝ := 1/unit n
def loss (k : ℝ) (n : ℕ) := k/32+1-2*slack n
def cost (d : ℕ) (u : ℝ) (n : ℕ) :=
  (u+unit n)*(((2*outer n+1)^d*d : ℕ) : ℝ)+unit n

theorem room (h : 0 < N) : 2*radius (innerR N) (count N) ≤ outer N := by
  rw [radius,innerR,count,outer,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem inner_pos (n : ℕ) : 1 ≤ innerR n := by unfold innerR;exact Nat.one_le_two_pow

theorem outer_mono {n : ℕ} (h : n ≤ N) : outer n ≤ outer N :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem outer_ge (n : ℕ) : innerR n ≤ outer n :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit;positivity

theorem unit_one (n : ℕ) : 1 ≤ unit n := one_le_pow₀ (by norm_num)

theorem slack_pos (n : ℕ) : 0 < slack n := one_div_pos.mpr (unit_pos n)

theorem slack_small (n : ℕ) : slack n ≤ 1 := one_div_le_one_div_of_le (by norm_num)
  (unit_one n) |>.trans (by norm_num)

theorem unit_next (n : ℕ) : unit (n+1) = unit n+unit n := by
  rw [unit,unit,pow_succ];ring

theorem loss_next (k : ℝ) (n : ℕ) : loss k (n+1) = loss k n + slack n := by
  rw [loss,loss,slack,slack,unit_next]
  have := unit_pos n
  field_simp
  ring

end Grove
end HH
