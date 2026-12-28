module

public import Holstein.RailSum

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

def rescue (b : ℕ) (q : Loop.Tile d L ℤ) (x : Sites d L) (A : Finset (Sites d L)) (n : ℕ) :=
  11 + 4300 * Trunk.rate b * n - fare x A -
    Trunk.rate b * ((Loop.bulk (Loop.trim q A):ℝ)+A.card)

def prize (b : ℕ) (q : Loop.Tile d L ℤ) (x : Sites d L) (A : Finset (Sites d L)) (n : ℕ) :=
  pos (rescue b q x A n + 7)

omit [NeZero L] in
theorem expense (c : Cool b k) (h : ‖J‖^2 ≤ 48*n)
    (H : Glow.Field d L) (q : Loop.Tile d L ℤ) (x : Sites d L) (A : Finset (Sites d L)) :
    pos (10000*Trunk.rank b (load q) A) * (ENNReal.ofReal (factor k H J) *
      pos (2+4201*Trunk.rate b*n-due b q x A H)) ≤ pos (rescue b q x A n - ‖H‖^2) := by
  have w : b ≤ Trunk.rank b (load q) A := by
    obtain ⟨_,_,a⟩ := (rank_ok b (load q) A).2;omega
  have t := (Nat.cast_le (α:=ℝ)).mpr w
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (factor_bound c H J)) bot_le) bot_le).trans ?_
  change pos _ * (pos _ * pos _) ≤ _
  rw [← pos_add,← pos_add]
  apply pos_mono
  unfold rescue due
  have m := rate_min b
  have y := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) n)
  have z := mul_le_mul_of_nonneg_right m (sq_nonneg ‖H‖)
  linarith only [t,y,z,h,Nat.cast_nonneg (α:=ℝ) n,sq_nonneg ‖H‖,Nat.cast_nonneg (α:=ℝ) b]

end Rail
end HH
