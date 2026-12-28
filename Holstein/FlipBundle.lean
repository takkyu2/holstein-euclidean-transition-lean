module

public import Holstein.FlipLegal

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

abbrev Pack (d L : ℕ) := Loop.Tile d L ℤ × Glow.Field d L

def polar (G : Glow.Field d L) (σ : Roads d L → Bool) :=
  vec fun e => if σ e then -G e else G e

def bundle (G : Glow.Field d L) (s : Sample d L) : Pack d L :=
  (s.1,polar G s.2)

def piece (A : Finset (Sites d L)) (P : Pack d L) : Pack d L :=
  (Loop.trim P.1 A,limitTo (foot A) P.2)

section
omit [NeZero L]

theorem polar_abs (G : Glow.Field d L) (σ : Roads d L → Bool) (e : Roads d L) :
    |polar G σ e| = |G e| := by
  simp only [polar,vec_eval]
  split <;> simp

theorem piece_empty (P : Pack d L) : piece ∅ P = 0 := by
  refine Prod.ext ?_ ?_
  · funext i j x;simp [piece,Loop.trim]
  ext e;simp [piece,limitTo,foot,vec_eval]

theorem piece_join (e : Disjoint A B) (P : Pack d L) :
    piece (A ∪ B) P = piece A P + piece B P := by
  refine Prod.ext ?_ ?_
  · funext i j x
    by_cases h : x ∈ A
    · simp [piece,Loop.trim,h,disjoint_left.mp e h]
    simp [piece,Loop.trim,h]
  ext t
  by_cases h : t.1 ∈ A
  · simp [piece,limitTo,h,foot,vec_eval,disjoint_left.mp e h]
  simp [piece,limitTo,h,foot,vec_eval]

theorem act_bundle (A : Finset (Sites d L)) (G : Glow.Field d L) (s : Sample d L) :
    bundle G (act A s) = bundle G s - piece A (bundle G s) - piece A (bundle G s) := by
  refine Prod.ext (mirror_eq ..) ?_
  ext e
  by_cases h : e.1 ∈ A <;> cases m : s.2 e <;>
    simp [bundle,piece,act,polar,vec_eval,switch,limitTo,foot,h,m]

theorem piece_act (e : Disjoint A B) (G : Glow.Field d L) (s : Sample d L) :
    piece B (bundle G (act A s)) = piece B (bundle G s) := by
  refine Prod.ext ?_ ?_
  · funext i j x
    by_cases h : x ∈ B
    · simp [piece,bundle,act,Loop.trim,mirror,h,disjoint_right.mp e h]
    simp [piece,bundle,act,Loop.trim,h]
  ext t
  by_cases h : t.1 ∈ B
  · simp [piece,bundle,act,limitTo,foot,vec_eval,polar,switch,h,disjoint_right.mp e h]
  simp [piece,bundle,act,limitTo,foot,vec_eval,h]

end

end Flip
end HH
