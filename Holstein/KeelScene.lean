module

public import Holstein.KeelSample

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}

def dark (o : Option Bool) (a : Sites d L → Color) := univ.filter fun x => face o (a x) ≠ .sc

def weight (S : Trial ρ₀) (v : ℝ) (a : Sites d L → Color) :=
  Bough.note (streets d L) S (tags a (v / Period.slope S.D) 0)

def bill (D : Book ρ₀) (a : Sites d L → Color) (F : Glow.Field d L) :=
  ∑ e : Roads d L, Bough.ordinary D (a (streets d L e).1) (a (streets d L e).2) (F e)

def truth (S : Trial ρ₀) (v : ℝ) (a : Sites d L → Color)
    (D : Glow.Field d L) (f : Sites d L → ℝ) := sample S a (v/ Period.slope S.D) (streets d L) D f

def coin (S : Trial ρ₀) (N : ℕ) (v : ℝ) (a : Sites d L → Color) :=
  ∏ x, chip S N (v/ Period.slope S.D) (a x)

structure Scene (j : d ≤ 3) (N L b : ℕ) [NeZero L] (τ p : ℝ) (S : Trial ρ₀) (v : ℝ) : Prop where
  low : 2 ≤ d
  side : 3 ≤ L
  large : 2*(S.m+1) < N
  heat : Melt.Rule b τ
  scale : stiffness S.D.c S.D.s = τ^2
  good : ∀ a : Sites d L → Color, Wick.Faithful j p (weight S v a)

omit [NeZero L] in
theorem coin_nn (S : Trial ρ₀) (v : ℝ) (a : Sites d L → Color) (N : ℕ) [NeZero N] :
    0 ≤ coin S N v a :=
  prod_nonneg fun _ _ => (Sheet.chip_pos _ _ N (NeZero.pos _) _).1

omit [NeZero L] in
theorem lit {x : Sites d L} : x ∈ (dark ρ₀ a)ᶜ ↔ face ρ₀ (a x) = .sc := by simp [dark]

end Keel
end HH
