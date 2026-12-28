module

public import Holstein.RailExpense

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Rail

open scoped ENNReal
open Period Z8 Wave Glow Grove Trunk Globe
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}

structure Removal (b : ℕ) (k δ : ℝ) (q : Loop.Tile d L ℤ) (G : Glow.Field d L)
    (X : Finset (Sites d L)) (l : List (Token d L)) (Y : Finset (Sites d L))
    (U V : Glow.Field d L → ℝ) (x : Sites d L) (A : Finset (Sites d L))
    (J : Glow.Field d L) (n : ℕ) : Prop where
  par : Params d L b k
  small : δ ≤ unit b
  scheme : Scheme b k q G X l Y
  bill : Bill b (load q) (l.map Token.core) Y x A
  seed : Seed (regions A (detach l A)) δ k V
  held : J ∈ spanOn (foot A)
  fee : ∀ z, flaw k V (z-J) - flaw k U z ≤ Trunk.rate b*n
  card : A.card ≤ Loop.bulk (Loop.trim q A)+n
  norm : ‖J‖^2 ≤ 48*n

variable (e : Removal b k δ q G X l Y U V x A J n)
include e

theorem Removal.single (p : Probe k D) (m : Loop.encodes H (Loop.trim q A))
    (g : cut (flat univ) H = H) :
    pos (10000*Trunk.rank b (load q) A) * costAt k U D (detach l A) H J ≤
      pos (rescue b q x A n - ‖H‖^2)*stream k V 1 0 (detach l A) 0 0 := by
  have h := e.scheme.remove e.bill e.par.side e.par.min e.par.max e.par.lo p e.seed
    e.small m g e.held e.fee e.card e.norm
  unfold costAt
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h bot_le) bot_le).trans ?_
  rw [← mul_assoc (ENNReal.ofReal _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (expense e.par.toCool e.norm H q x A) bot_le

theorem Removal.total (p : Probe k D) (m : Loop.encodes H (Loop.trim q A))
    (g : cut (flat univ) H = H) :
    pos (10000*Trunk.rank b (load q) A) * Rail.total k U D (detach l A) H J ≤
      prize b q x A n * allWind k V 1 0 (detach l A) 0 0 := by
  have a := gaussian e.par.min e.par.max H
  unfold Rail.total
  rw [← ENNReal.tsum_mul_left,prize,pos_add]
  refine le_trans ?_ (mul_le_mul' (mul_le_mul_of_nonneg_left a bot_le) (main_le ..))
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun w => ?_
  rw [← pos_add,← sub_eq_add_neg]
  exact e.single p (encode_wind m w) (fixed_wind g w)

end Rail
end HH
