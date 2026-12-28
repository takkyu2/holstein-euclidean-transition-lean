module

public import Holstein.RailTerminal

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

def credit (b : ℕ) (q : Loop.Tile d L ℤ) (A : Finset (Sites d L)) :=
  ENNReal.ofReal (unit (8192*Trunk.rank b (load q) A))

omit [NeZero L] in
theorem credit_one (b : ℕ) (q : Loop.Tile d L ℤ) (A : Finset (Sites d L)) :
    1 ≤ credit b q A := by
  rw [credit,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (unit_one _)

omit [NeZero L] in
theorem credit_le (b : ℕ) (q : Loop.Tile d L ℤ) (A : Finset (Sites d L)) :
    credit b q A ≤ pos (10000*Trunk.rank b (load q) A) := by
  refine ENNReal.ofReal_le_ofReal ((unit_exp _).trans (exp_le_exp.mpr ?_))
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (Trunk.rank b (load q) A)]

variable (e : Removal b k δ q G X l Y U V x A J n)
include e

theorem Removal.repay (m : Loop.encodes H (Loop.trim q A))
    (g : cut (flat univ) H = H) :
    credit b q A * allWind k U 1 0 (detach l A) H J ≤
      prize b q x A n * allWind k V 1 0 (detach l A) 0 0 :=
  (mul_le_mul' (credit_le ..) (wind_total ..)).trans (e.total (probe_zero ..) m g)

theorem Removal.remainder (u : A=Y) (p : Probe k D)
    (r : Seed (regions Y l) δ k U) (m : Loop.encodes H (Loop.trim q A))
    (g : cut (flat univ) H = H) :
    fuel δ l D * Rail.total k U D l H J ≤
       ENNReal.ofReal (‖D‖^2) * (prize b q x A n * allWind k V 1 0 l 0 0) := by
  subst A
  have a := e.total p m g
  rw [tail_list e.scheme] at a
  have w := (e.scheme.invoice e.bill).1
  refine (mul_le_mul_of_nonneg_right (terminal_fuel e.scheme e.par e.small r w D)
    bot_le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left a bot_le

end Rail
end HH
