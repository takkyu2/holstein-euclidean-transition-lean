module

public import Holstein.FlipMirror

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

def sites (C : Finset (Sites d L)) (q : Loop.Tile d L ℤ) := C ∪ Loop.marks q

def Frame (b : ℕ) (C : Finset (Sites d L)) (q : Loop.Tile d L ℤ)
    (p : List (Finset (Sites d L))) (Y : Finset (Sites d L)) :=
  Scan b (load q) (neutral q) (sites C q) p Y

def front (b : ℕ) (C : Finset (Sites d L)) (q : Loop.Tile d L ℤ) :=
  (scan b (load q) (neutral q) (sites C q)).choose

def back (b : ℕ) (C : Finset (Sites d L)) (q : Loop.Tile d L ℤ) :=
  (scan b (load q) (neutral q) (sites C q)).choose_spec.choose

omit [NeZero L] in
theorem chosen (b : ℕ) (C : Finset (Sites d L)) (q : Loop.Tile d L ℤ) :
    Frame b C q (front b C q) (back b C q) :=
  (scan b (load q) (neutral q) (sites C q)).choose_spec.choose_spec

omit [NeZero L] in
theorem Frame.eq (h : Frame b C q p Y) : front b C q = p ∧ back b C q = Y :=
  Scan.unique (chosen ..) h

theorem Frame.mirror (h : Frame b C q p Y) (e : A ∈ p) :
    Frame b C (mirror A q) p Y := by
  unfold Frame sites at *
  rw [mirror_marks,mirror_load]
  refine h.stable (fun B v => mirror_neutral _ (Or.inr
    ((h.output e).2.2.2.2.2.2.symm.mono_left v))) ?_
  intro B w T sub
  apply mirror_neutral
  by_cases j : B = A
  · exact Or.inl (j ▸ sub)
  rcases ordered h.order w e j with u|u
  · exact Or.inr (u.2.1.mono_left sub)
  exact Or.inr (u.2.1.symm.mono_left sub)

theorem Frame.model (v : Params d L b k) (h : Frame b C q p Y)
    (g : Legal q) (j : ∀ i, |G i| ≤ π) :
    ∃ l, Scheme b k q G (sites C q) l Y ∧ l.map Token.core = p := by
  obtain ⟨u,t⟩ := g
  obtain ⟨l,Z,w⟩ := organize v.side v.min v.max v.hi j (show Loop.marks q ⊆ sites C q from subset_union_right) t
  obtain ⟨a,rfl⟩ := Scan.unique h w.scan
  exact ⟨l,w,a.symm⟩

end Flip
end HH
