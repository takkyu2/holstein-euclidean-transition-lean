module

public import Holstein.WickTiny
public import Holstein.WickSmooth

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}
variable {p : ℝ} {w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}
    {k : ℝ} {Y : Finset (Sites d L)} {l : List (Grove.Token d L)}
    {I T : Finset (Roads d L)}

def price (v : d ≤ 3) (p : ℝ) (Q : Finset (Sites d L)) :=
  let G := grid v L
  p^Q.card * Net.partition (G.debit p) (univ \ G.halo Q)

variable (f : Faithful v p w)
include f

theorem Faithful.charge (a : Good v C) (u : Tiny D) (θ : Sites d L → ℝ) :
    p^C.card + w (D+grad θ) C = p^C.card * exp (-term p w C (D+grad θ)) := by
  have y := pow_pos (f.seed 0).pos C.card
  have b := (f.normal a).lower (dilute_half (card_pos.mpr a.filled)) (warp C (D+grad θ))
  simp only [term,costAt,Prism.bill,neg_neg]
  rw [exp_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) b),f.tiny a u θ,
    mul_add,mul_one,mul_div_cancel₀ _ y.ne']

theorem Faithful.price_pos (Q : Finset (Sites d L)) : 0 < price v p Q :=
  mul_pos (pow_pos (f.seed 0).pos Q.card) ((f.seed 0).positive _)

end Wick
end HH
