module

public import Holstein.FlipApply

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

def baseline (k : ℝ) (V : Finset (Sites d L) → Glow.Field d L → ℝ) (G : Glow.Field d L)
    (A : Finset (Sites d L)) (s : Sample d L) :=
  atom k (V A) (wipe A G) 1 0 (clip A s)

variable (i : Bill b (load s₀.1) (l.map Token.core) Y x A)
include r s i

theorem held_back (t : Carries 1 H (Loop.trim s₀.1 A)) :
    orbit act ((detach l A).map Token.core) (atom k U G 1 0) s₀ =
      allWind k U 1 0 (detach l A) H (coreField A G s₀.2) := by
  have j : FitsList 1 (bundle G s₀) (detach l A) :=
    fun _ e => fits_plain s _ (detach_mem.mp e).1
  refine integral (periodic_one _ _) (s.detached i) j ?_ _ _
  rw [remaining (s.detached i) (by rw [detached_cover s i];exact fix_bundle G _ _ r.held)]
  exact ⟨t,rfl⟩

theorem reduce_base :
    orbit act ((detach l A).map Token.core) (baseline k V G A) s₀ =
      allWind k (V A) 1 0 (detach l A) 0 0 := by
  unfold baseline
  rw [orbit_clip]
  refine integral (periodic_one _ _) (s.detached i) (fits_cut s i) ?_ _ _
  rw [remaining_clip (s.detached i) (by rw [detached_cover s i];exact fix_bundle G _ _ r.held)]
  exact tracks_zero _

theorem reduce_credit :
    credit b s₀.1 A * orbit act ((detach l A).map Token.core) (atom k U G 1 0) s₀ ≤
      prize b s₀.1 x A (count C A) * orbit act ((detach l A).map Token.core)
        (baseline k V G A) s₀ := by
  obtain ⟨H,t,y⟩ := (legal_piece s i).transverse
  rw [held_back r s i t,reduce_base r s i]
  exact (removal r s i).repay t.encodes y

end Flip
end HH
