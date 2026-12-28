module

public import Holstein.WickCost
public import Holstein.PrismLog
public import Holstein.MeltRule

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

structure Faithful (v : d ≤ 3) (p : ℝ)
    (w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ) : Prop where
  seed : ∀ b, (grid v L).Seed p (w b)
  gentle : ∀ C, Good v C → Prism.Mild ((Net.dilute*p)^C.card) (fun b => w b C)
  flip : ∀ b C, w (-b) C = w b C
  spin : ∀ C b a (n : Sites d L → ℤ),
    (∀ e ∈ incident C, a e = b e + (n (streets d L e).1 • (2*π) - n (streets d L e).2 • (2*π))) →
    w a C = w b C

def costAt (p : ℝ) (w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ) (C : Finset (Sites d L)) :=
  Prism.bill (fun b => w b C / p^C.card)

def term (p : ℝ) (w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ) (C : Finset (Sites d L))
    (F : Glow.Field d L) := costAt p w C (warp C F)

variable (a : Good v C) (f : Faithful v p w)
include a f

theorem Faithful.normal : Prism.Mild (Net.dilute^C.card) (fun b => w b C / p^C.card) := by
  have j := (f.gentle C a).divide (pow_pos (f.seed 0).pos C.card)
  rwa [mul_pow,mul_div_cancel_right₀ _ (pow_pos (f.seed 0).pos _).ne'] at j

theorem Faithful.regular : Prism.Mild (12*Net.dilute^C.card) (costAt p w C) :=
  (f.normal a).fee (dilute_half (card_pos.mpr a.filled))

end Wick
end HH
