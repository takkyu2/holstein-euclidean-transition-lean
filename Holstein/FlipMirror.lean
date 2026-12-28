module

public import Holstein.FlipPartition
public import Holstein.TrunkStable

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

abbrev Sample (d L : ℕ) := Loop.Tile d L ℤ × (Roads d L → Bool)

def mirror (A : Finset (Sites d L)) (q : Loop.Tile d L ℤ) : Loop.Tile d L ℤ :=
  fun i j x => if x ∈ A then -q i j x else q i j x

def switch (A : Finset (Sites d L)) (σ : Roads d L → Bool) : Roads d L → Bool :=
  fun e => if e.1 ∈ A then !σ e else σ e

def act (A : Finset (Sites d L)) (s : Sample d L) : Sample d L :=
  (mirror A s.1,switch A s.2)

section
omit [NeZero L]

theorem mirror_twice (A : Finset (Sites d L)) (q : Loop.Tile d L ℤ) :
    mirror A (mirror A q) = q := by
  funext i j x
  by_cases e : x ∈ A <;> simp [mirror,e]

theorem invol (A : Finset (Sites d L)) : Function.Involutive (act A) := by
  intro s
  refine Prod.ext (mirror_twice ..) ?_
  funext e
  by_cases g : e.1 ∈ A <;> simp [act,switch,g]

theorem mirror_eq (A : Finset (Sites d L)) (q : Loop.Tile d L ℤ) :
    mirror A q = q - Loop.trim q A - Loop.trim q A := by
  funext i j x
  by_cases g : x ∈ A <;> simp [mirror,Loop.trim,g]

theorem mirror_mass (A : Finset (Sites d L)) (q : Loop.Tile d L ℤ) (x : Sites d L) :
    Loop.loadAt (mirror A q) x = Loop.loadAt q x := by
  by_cases g : x ∈ A <;> simp [Loop.loadAt,mirror,g]

theorem mirror_load (A : Finset (Sites d L)) (q : Loop.Tile d L ℤ) :
    load (mirror A q) = load q := by
  funext x
  simp only [load,mirror_mass]

theorem mirror_marks (A : Finset (Sites d L)) (q : Loop.Tile d L ℤ) :
    Loop.marks (mirror A q) = Loop.marks q := by simp only [Loop.marks,mirror_mass]

theorem mirror_neutral (q : Loop.Tile d L ℤ) (e : C ⊆ A ∨ Disjoint C A) :
    neutral q C ↔ neutral (mirror A q) C := by
  rcases e with t|t
  · have h (i j) : ∑ x ∈ C, mirror A q i j x = -∑ x ∈ C, q i j x := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun x j => ite_eq_left (t j)
    simp only [neutral,h,neg_eq_zero]
  have h (i j) : ∑ x ∈ C, mirror A q i j x = ∑ x ∈ C, q i j x :=
    sum_congr rfl fun x j => ite_eq_right (disjoint_left.mp t j)
  simp only [neutral,h]

end

end Flip
end HH
