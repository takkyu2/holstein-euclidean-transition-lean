module

public import Holstein.RailWaves

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

structure Cool (b : ℕ) (k : ℝ) : Prop where
  lo : 10000 * Trunk.rate b ≤ k
  hi : k ≤ unit b

theorem Cool.large (h : Cool b k) : 1024 ≤ k :=
  by linarith only [h.lo,rate_min b]

theorem Cool.pos (h : Cool b k) : 0 < k := lt_of_lt_of_le (by norm_num) h.large

theorem unit_exp (n : ℕ) : unit n ≤ exp n := by
  have a : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  simpa [unit,← exp_nat_mul] using pow_le_pow_left₀ (by norm_num) a n

def factor (k : ℝ) (H J : Glow.Field d L) :=
  1 + 300*k^2*(‖H‖^2+‖J‖^2)

omit [NeZero L] in
theorem factor_one (k : ℝ) (H J : Glow.Field d L) : 1 ≤ factor k H J :=
  le_add_of_nonneg_right (by positivity)

omit [NeZero L] in
theorem factor_bound (h : Cool b k) (H J : Glow.Field d L) :
    factor k H J ≤ exp (9+2*b+‖H‖^2+‖J‖^2) := by
  have a : 300 ≤ exp 9 := by
    have t := unit_exp 9
    norm_num [unit] at t
    exact le_trans (by norm_num) t
  have f := (mul_le_mul a (pow_le_pow_left₀ h.pos.le (h.hi.trans (unit_exp b)) 2)
    (sq_nonneg k) (exp_pos _).le)
  have u : 1 ≤ 300*k^2 := by nlinarith only [h.large,sq_nonneg (k-1024)]
  have p := mul_le_mul f (add_one_le_exp (‖H‖^2+‖J‖^2)) (by positivity) (by positivity)
  rw [sq (exp _),← exp_add,← exp_add,← exp_add] at p
  rw [show 9+2*(b:ℝ)+‖H‖^2+‖J‖^2 = 9+((b:ℝ)+b)+(‖H‖^2+‖J‖^2) by ring]
  unfold factor
  linarith only [p,u]

end Rail
end HH
