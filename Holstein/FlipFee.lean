module

public import Holstein.FlipSettle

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

theorem empty_fee (h : Frame b C s₀.1 p ∅) (k : ℝ)
    (G : Glow.Field d L) (U : Glow.Field d L → ℝ)
    (V : Finset (Sites d L) → Glow.Field d L → ℝ) (x : Sites d L) :
    orbit act p (fine b k C G U V x) s₀ =
      ENNReal.ofReal (amount b (load s₀.1) p ∅ x) *
        orbit act p (atom k U G 1 0) s₀ := by
  classical
  unfold fine amount
  rw [orbit_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => (unit_pos _).le),sum_mul,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [orbit_debit h (fun _ t => t),ite_eq_left rfl,credit]

theorem end_fee (h : Frame b C s₀.1 p Y) (u : Y.Nonempty) (k : ℝ)
    (G : Glow.Field d L) (U : Glow.Field d L → ℝ)
    (V : Finset (Sites d L) → Glow.Field d L → ℝ) (x : Sites d L) :
    orbit act p (fine b k C G U V x) s₀ =
      prize b s₀.1 x Y (count C Y) * orbit act p (baseline k V G Y) s₀ := by
  classical
  unfold fine
  rw [orbit_sum,sum_eq_single Y]
  · rw [orbit_debit h (fun _ t => t)]
    simp [Bill,u.ne_empty]
  · intro B _ j
    rw [orbit_debit h (fun _ t => t)]
    simp [Bill,u.ne_empty,j]
  simp

end Flip
end HH
