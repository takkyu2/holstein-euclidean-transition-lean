module

public import Holstein.FlipMatch

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Flip

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {A B X Y : Finset (Sites d L)} {x y : Sites d L} {i j : Fin d}
    {a r k s t : ℝ} {u v : Loop.Chain d L ℤ} {w z : Fin d → ℤ}
    {F G H J : Glow.Field d L}
variable {U V : Glow.Field d L → ℝ} {O P : Glow.Field d L → ℝ≥0∞}
    {D E : Glow.Field d L} {l : List (Token d L)} {δ : ℝ}
variable {C Z : Finset (Sites d L)} {p o : List (Finset (Sites d L))}
    {σ : Roads d L → Bool} {a₀ : Token d L}
variable {s₀ : Sample d L} {f g : Sample d L → ℝ≥0∞}
variable {W W₁ W₂ : Pack d L}

def clip (A : Finset (Sites d L)) (s : Sample d L) : Sample d L :=
  (s.1-Loop.trim s.1 A,s.2)

def wipe (A : Finset (Sites d L)) (G : Glow.Field d L) :=
  G - limitTo (foot A) G

section
omit [NeZero L]

theorem commute (A B : Finset (Sites d L)) (s : Sample d L) :
    clip A (act B s) = act B (clip A s) := by
  refine Prod.ext ?_ rfl
  funext i j x
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;>
    simp [clip,act,mirror,Loop.trim,a,b]

theorem orbit_clip (A : Finset (Sites d L)) (p : List (Finset (Sites d L)))
    (f : Sample d L → ℝ≥0∞) (s : Sample d L) :
    orbit act p (fun t => f (clip A t)) s = orbit act p f (clip A s) := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih => rw [orbit,orbit,ih,ih,commute]

theorem clip_bundle (A : Finset (Sites d L)) (G : Glow.Field d L) (s : Sample d L) :
    bundle (wipe A G) (clip A s) = bundle G s - piece A (bundle G s) := by
  refine Prod.ext rfl ?_
  ext e
  by_cases h : e ∈ foot A <;> cases f : s.2 e <;>
    simp [clip,wipe,piece,bundle,polar,limitTo,vec_eval,h,f]

theorem clip_other (h : Disjoint A B) (G : Glow.Field d L) (s : Sample d L) :
    piece B (bundle (wipe A G) (clip A s)) = piece B (bundle G s) := by
  refine Prod.ext ?_ ?_
  · funext i j x
    by_cases t : x ∈ B
    · simp [piece,bundle,clip,Loop.trim,t,disjoint_right.mp h t]
    simp [piece,bundle,clip,Loop.trim,t]
  ext e
  by_cases t : e.1 ∈ B
  · simp [piece,bundle,clip,wipe,polar,limitTo,foot,t,vec_eval,disjoint_right.mp h t]
  simp [piece,bundle,clip,limitTo,foot,t,vec_eval]

end

end Flip
end HH
