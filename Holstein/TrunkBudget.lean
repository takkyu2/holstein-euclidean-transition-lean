module

public import Holstein.TrunkSizeFee

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}

theorem unit_mul (m n : ℕ) : unit m*unit n = unit (m+n) := (pow_add ..).symm

theorem unit_plus {x y : ℝ} (h : x ≤ unit m) (g : y ≤ unit n) (t : m < r) (u : n < r) :
    x+y ≤ unit r := by
  rw [← Nat.sub_add_cancel (show 1 ≤ r by omega),unit_next]
  exact add_le_add (h.trans (unit_ge (by omega))) (g.trans (unit_ge (by omega)))

theorem section_le (n : ℕ) : 8+4*((780*n:ℕ):ℝ) ≤ unit (n/8+15) := by
  unfold unit
  have a : 8+4*(780*n) ≤ 2^(n/8)*32768 := by
    have t := Nat.lt_two_pow_self (n:=n/8)
    omega
  rw [pow_add]
  exact_mod_cast a

theorem budget_bound (h : d ≤ 3) (g : m ≤ 2^r) (n : ℕ) :
    Loop.budget d m (780*n) ≤ unit (9*r+n/8+33) := by
  have w : (m:ℝ) ≤ unit r := by unfold unit;exact_mod_cast g
  have j : 0 < unit r := unit_pos r
  have k : 2*π ≤ unit 3 := by unfold unit;linarith only [Real.pi_le_four]
  have y := mul_le_mul w (fee_mono h w) (by unfold Loop.fee;positivity) j.le
  have p := mul_le_mul (mul_le_mul w k (by positivity) j.le) (section_le n) (by positivity)
    (mul_nonneg j.le (unit_pos _).le)
  rw [unit_mul] at y
  rw [unit_mul,unit_mul] at p
  exact unit_plus y p (by omega) (by omega)

end Trunk
end HH
