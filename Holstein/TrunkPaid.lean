module

public import Holstein.TrunkDebit

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable [NeZero L] {i j : Fin d} {F : Glow.Field d L} {q : Loop.Tile d L ℤ}
variable {k : ℝ} {p : List (Finset (Sites d L))} {u : Loop.Chain d L ℤ}
    {G : Glow.Field d L}
variable {a c : Token d L} {l : List (Token d L)}
variable {H J v : Glow.Field d L} {s t : ℝ}

def due (b : ℕ) (q : Loop.Tile d L ℤ) (x : Sites d L) (A : Finset (Sites d L))
    (H : Glow.Field d L) :=
  fare x A + 32768 * rank b (load q) A +
    rate b * ((Loop.bulk (Loop.trim q A) : ℝ) + A.card + ‖H‖^2)

theorem offset_bound (b : ℕ) (c : 10000*rate b ≤ k)
    (m : k*‖v‖^2 ≤ 1) (e : Wave.cut (Glow.flat univ) H = H) :
    29*rate b*‖H‖^2 ≤ Grove.gain k (v+(H-J)) + 87*rate b*‖J‖^2 + 1 := by
  have y := mul_le_mul_of_nonneg_left (offset v H J e) (rate_pos b).le
  have f : 87*rate b ≤ (k-k/16)/2 := by linarith only [c,rate_pos b]
  have x := mul_le_mul_of_nonneg_right f
    (sq_nonneg ‖Wave.cut (Glow.flat univ) (v+(H-J))‖)
  have u := (mul_le_mul_of_nonneg_right
    (show 87*rate b ≤ k by linarith only [c,rate_pos b]) (sq_nonneg ‖v‖)).trans m
  unfold Grove.gain
  linarith only [y,x,u]

theorem payable (j : d ≤ 3) (h : 3 ≤ L) (i : near x (rank b (load q) A) A)
    (p : Tight b (load q) (neutral q) A) (t : Loop.encodes H (Loop.trim q A))
    (c : 10000*rate b ≤ k) (m : k*‖v‖^2 ≤ 1) (e : Wave.cut (Glow.flat univ) H = H)
    (a : A.card ≤ Loop.bulk (Loop.trim q A) + n) (l : ‖J‖^2 ≤ 48*n) :
    due b q x A H ≤ Grove.gain k (v+(H-J)) + 4200*rate b*n + 1 := by
  have y := offset_bound (J:=J) b c m e
  have u := debit j h i p t
  have f := Loop.flux_lower j t
  have z : (A.card:ℝ) ≤ Loop.bulk (Loop.trim q A) + (n:ℝ) := by exact_mod_cast a
  have g := (rate_pos b).le
  unfold due
  linarith only [y,u,mul_le_mul_of_nonneg_left l g,mul_le_mul_of_nonneg_left f g,
    mul_le_mul_of_nonneg_left z g,mul_nonneg g (Nat.cast_nonneg (α:=ℝ) n)]

end Trunk
end HH
