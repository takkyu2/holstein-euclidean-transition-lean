module

public import Holstein.MeltFlaw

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

structure Law (b : ℕ) (k : ℝ) (a z : Glow.Field d L → ℝ≥0∞) (w : Sites d L → ℝ≥0∞) : Prop where
  angle : ∀ {x y F}, reads x y F → ‖F‖ ≤ 30 →
    a F ≤ Rail.blur b k * z 0 + 2 * (w x + w y)
  twist : ∀ {D}, Probe k D → Rail.tilt k D * (z D + z (-D)) ≤
    2*z 0 + 6*(lengthSq D * z 0 + weighted D w)

theorem Law.bound (p : Law b k a z₀ w) (h : ∀ x, w x ≤ w' x) : Law b k a z₀ w' where
  angle q t := (p.angle q t).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (h _) (h _)) bot_le) _)
  twist q := (p.twist q).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (weighted_mono _ h) _) bot_le) _)

omit [NeZero L] in
theorem weighted_mul (D : Glow.Field d L) (w : Sites d L → ℝ≥0∞) (c : ℝ≥0∞) :
    weighted D (fun x => c*w x) = c*weighted D w := by
  unfold weighted
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

theorem Law.scale (p : Law b k a z₀ w) (c : ℝ≥0∞) :
    Law b k (fun F => c*a F) (fun D => c*z₀ D) (fun x => c*w x) := by
  constructor
  · intro x y F u g
    refine (mul_le_mul_of_nonneg_left (p.angle u g) (bot_le : 0 ≤ c)).trans_eq ?_
    rw [mul_add,← mul_add c (w x),mul_left_comm c (Rail.blur b k),mul_left_comm c 2]
  intro D t
  rw [weighted_mul,← mul_add,mul_left_comm (Rail.tilt k D)]
  refine (mul_le_mul_of_nonneg_left (p.twist t) bot_le).trans_eq ?_
  rw [mul_add,mul_left_comm c 2,mul_left_comm c 6,mul_add c,mul_left_comm c (lengthSq D)]

end Crest
end HH
