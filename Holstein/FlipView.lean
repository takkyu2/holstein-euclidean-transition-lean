module

public import Holstein.FlipFee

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
    (s : Scheme b k s₀.1 (polar G s₀.2) (sites C s₀.1) l ∅)

include r s

theorem normal (D : Glow.Field d L) :
    orbit act (l.map Token.core) (atom k U G 1 D) s₀ = allWind k U 1 D l 0 0 := by
  refine integral (periodic_one _ _) s.plan (fits_plain s) ?_ _ _
  rw [remaining s.plan (by rw [s.all];exact fix_bundle G _ _ r.held),piece_empty]
  exact tracks_zero _

theorem visible (e : reads x y F) (h : ‖F‖ ≤ 30)
    (g : ∀ a ∈ l, outer a.n ≤ sep x a.z ∧ outer a.n ≤ sep y a.z) :
    orbit act (l.map Token.core) (atom k U G (Wave.defect F) 0) s₀ ≤
      blur b k * orbit act (l.map Token.core) (atom k U G 1 0) s₀ := by
  rw [normal r s]
  have a : FitsList (Wave.defect F) (bundle G s₀) l :=
    fun a i => tracks_test (s.parts _ i) e (g a i).1 (g a i).2
  have t : Tracks (Wave.defect F) 0 0 (residue (bundle G s₀) l) := by
    rw [remaining s.plan (by rw [s.all];exact fix_bundle G _ _ r.held),piece_empty]
    exact tracks_zero _
  rw [integral (periodic_angle e) s.plan a t]
  exact (prepared r s).visible e h g

omit r in
theorem hidden (a : a₀ ∈ l) (j : sep x a₀.z ≤ outer a₀.n) :
    orbit act (l.map Token.core) (atom k U G 1 0) s₀ ≤
      orbit act (l.map Token.core) (fine b k C G U V x) s₀ := by
  have f : Frame b C s₀.1 (l.map Token.core) ∅ := s.scan
  rw [empty_fee f]
  have h := ENNReal.ofReal_le_ofReal ((unit_one _).trans (s.cover a j))
  rw [ENNReal.ofReal_one] at h
  exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h bot_le)

end Flip
end HH
