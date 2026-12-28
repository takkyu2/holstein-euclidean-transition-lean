module

public import Holstein.FlipEnd

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L}
    {k : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U : Glow.Field d L → ℝ} {V : Finset (Sites d L) → Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}
variable (r : Scene b k C G U V)
    (s : Scheme b k s₀.1 (polar G s₀.2) (sites C s₀.1) l Y)

include r s

theorem force (p : Probe k D) :
    tilt k D * (orbit act (l.map Token.core) (atom k U G 1 D) s₀ +
      orbit act (l.map Token.core) (atom k U G 1 (-D)) s₀) ≤
      2*orbit act (l.map Token.core) (atom k U G 1 0) s₀ +
        6*(lengthSq D * orbit act (l.map Token.core) (atom k U G 1 0) s₀ +
          weighted D (fun x => orbit act (l.map Token.core) (fine b k C G U V x) s₀)) := by
  rcases eq_empty_or_nonempty Y with t|t
  · subst Y
    have a := (prepared r s).no_left p
    rw [← normal r s D,← normal r s (-D),← normal r s 0,mul_assoc] at a
    exact a.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (fee_empty r s rfl D) bot_le) _)
  exact (charge_last r s t p).trans (add_le_add_right
    (mul_le_mul' (by norm_num : (2:ℝ≥0∞) ≤ 6) le_add_self) _)

end Flip
end HH
