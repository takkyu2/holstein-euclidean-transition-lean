module

public import Holstein.CrestRare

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
variable {a a' z₀ z₁ : Glow.Field d L → ℝ≥0∞} {w w' : Sites d L → ℝ≥0∞}
    {α : Type} {s : Finset α} {c : ℝ≥0∞}
    {f g : α → Glow.Field d L → ℝ≥0∞} {r₁ : α → Sites d L → ℝ≥0∞}
variable {N : α → Finset (Sites d L)} {μ : α → ℝ≥0∞}

omit [NeZero L] in
theorem Rare.rent_le (a : Rare b s N μ) (x : Sites d L) (t : C ≠ ∅) :
    ∑ i ∈ s, rent b (N i) x C * μ i ≤
      Rail.pos (-Trunk.fare x C) * (Rail.pos (-Trunk.rate b/4) * ∑ i ∈ s, μ i) := by
  let p := Rail.pos (-Trunk.fare x C-Trunk.rate b/2*C.card)
  have g (i) : rent b (N i) x C * μ i = p * (key b (C ∩ N i) * μ i) := by
    unfold p
    rw [rent,key,Flip.count,← mul_assoc,← pos_add]
    congr 2
    ring
  simp_rw [g]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (a.lock C) bot_le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  have j := (pow_le_pow_left' (show (2:ℝ≥0∞) ≤ 4 by norm_num) C.card).trans
    (pos_nat _)
  refine (mul_le_mul_of_nonneg_left j bot_le).trans ?_
  unfold p
  rw [← pos_add,← pos_add]
  apply Rail.pos_mono
  have v : (1:ℝ) ≤ C.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr t)
  nlinarith only [v,rate_min b,mul_le_mul_of_nonneg_right (rate_min b) (Nat.cast_nonneg (α:=ℝ) C.card)]

end Crest
end HH
