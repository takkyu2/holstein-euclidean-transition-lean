module

public import Holstein.FlipView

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

variable (u₀ : Y.Nonempty)
include u₀

omit [NeZero L] in
theorem last_bill (b : ℕ) (q : Loop.Tile d L ℤ) (p : List (Finset (Sites d L)))
    (x : Sites d L) : Bill b (load q) p Y x Y := by
  simp [Bill,u₀.ne_empty]

include r s

theorem full_last (x : Sites d L) :
    orbit act (l.map Token.core) (atom k U G 1 0) s₀ ≤
      orbit act (l.map Token.core) (fine b k C G U V x) s₀ := by
  have e : Frame b C s₀.1 (l.map Token.core) Y := s.scan
  rw [end_fee e u₀]
  have t := reduce_credit r s (last_bill u₀ b s₀.1 (l.map Token.core) x)
  rw [tail_list s] at t
  exact ((one_mul _).symm.le.trans
    (mul_le_mul_of_nonneg_right (credit_one _ _ _) bot_le)).trans t

theorem last_fee (h : Carries 1 H (Loop.trim s₀.1 Y)) (g : cut (flat univ) H = H)
    (p : Probe k D) (x : Sites d L) :
    fuel (unit b) l D * Rail.total k U D l H (coreField Y G s₀.2) ≤
      ENNReal.ofReal (‖D‖^2) * orbit act (l.map Token.core) (fine b k C G U V x) s₀ := by
  have e : Frame b C s₀.1 (l.map Token.core) Y := s.scan
  have i := last_bill u₀ b s₀.1 (l.map Token.core) x
  have t := reduce_base r s i
  rw [tail_list s] at t
  rw [end_fee e u₀,t]
  exact (removal r s i).remainder rfl p (start_seed r s) h.encodes g

end Flip
end HH
