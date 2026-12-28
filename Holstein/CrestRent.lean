module

public import Holstein.CrestPrice

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Crest

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea Melt
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {Y Z : Finset (Sites d L)} {p : Roads d L → Mode}

def rent (b : ℕ) (M : Finset (Sites d L)) (x : Sites d L) (C : Finset (Sites d L)) :=
  Rail.pos (4300*Trunk.rate b*Flip.count M C - Trunk.fare x C - Trunk.rate b/2*C.card)

def bill (b : ℕ) (M : Finset (Sites d L)) (x : Sites d L) :=
  ∑ C ∈ univ.erase ∅, rent b M x C

omit [NeZero L] in
theorem fees (j : d ≤ 3) (b : ℕ) (M : Finset (Sites d L)) (x : Sites d L) (v : C ≠ ∅) :
    Flip.price b M x C * (2^(foot C).card * Rail.pos ((3+2*b)*(foot C).card)) ≤ rent b M x C := by
  have a := (pow_le_pow_left' (show (2:ℝ≥0∞) ≤ 4 by norm_num) (foot C).card).trans
    (pos_nat _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a bot_le) bot_le).trans ?_
  rw [Flip.price,rent,← pos_add,← pos_add]
  apply Rail.pos_mono
  have e : ((foot C).card:ℝ) ≤ 3*C.card := by
    rw [foot,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast j) (Nat.cast_nonneg _)
  have p : (1:ℝ) ≤ C.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr v)
  unfold Trunk.rate
  linarith only [e,p,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) b),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (Nat.cast_nonneg (α:=ℝ) C.card)]

end Crest
end HH
