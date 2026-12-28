module

public import Holstein.FlipReduce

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

theorem freeze (m : ∀ A ∈ o, A ∈ p) (v : Frame b C s₀.1 p Y)
    (e : ∀ t : Sample d L, Frame b C t.1 p Y → load t.1 = load s₀.1 → f t = g t) :
    orbit act o f s₀ = orbit act o g s₀ := by
  induction o generalizing s₀ with
  | nil => exact e _ v rfl
  | cons A o ih =>
    have j : ∀ A ∈ o, A ∈ p := fun A i => m A (List.mem_cons_of_mem _ i)
    have y := v.mirror (m _ List.mem_cons_self)
    rw [orbit,orbit,ih j v e,ih j (s₀:=act A s₀) y (fun t h u =>
      e t h (u.trans (mirror_load ..)))]

omit [NeZero L] in
theorem prize_eq {q' : Loop.Tile d L ℤ} (e : load q' = load q)
    (b : ℕ) (x : Sites d L) (A : Finset (Sites d L)) (n : ℕ) :
    prize b q' x A n = prize b q x A n := by
  have t := congrArg (fun μ => Trunk.mass μ A) e
  simp only [trim_mass,Nat.add_right_inj] at t
  rw [prize,prize,rescue,rescue,t]

def earns (b : ℕ) (C : Finset (Sites d L)) (q : Loop.Tile d L ℤ)
    (x : Sites d L) (A : Finset (Sites d L)) :=
  Bill b (load q) (front b C q) (back b C q) x A

open scoped Classical in
def debitAt (b : ℕ) (k : ℝ) (C : Finset (Sites d L)) (G : Glow.Field d L)
    (U : Glow.Field d L → ℝ) (V : Finset (Sites d L) → Glow.Field d L → ℝ)
    (x : Sites d L) (A : Finset (Sites d L)) (t : Sample d L) :=
  if earns b C t.1 x A then
    if back b C t.1 = ∅ then credit b t.1 A * atom k U G 1 0 t
    else prize b t.1 x A (count C A) * baseline k V G A t
  else 0

def grant (b : ℕ) (k : ℝ) (C : Finset (Sites d L)) (G : Glow.Field d L)
    (V : Finset (Sites d L) → Glow.Field d L → ℝ)
    (x : Sites d L) (A : Finset (Sites d L)) (t : Sample d L) :=
  prize b t.1 x A (count C A) * baseline k V G A t

theorem orbit_grant (v : Frame b C s₀.1 p Y) (m : ∀ A ∈ o, A ∈ p)
    (k : ℝ) (G : Glow.Field d L) (V : Finset (Sites d L) → Glow.Field d L → ℝ)
    (x : Sites d L) (A : Finset (Sites d L)) :
    orbit act o (grant b k C G V x A) s₀ =
      prize b s₀.1 x A (count C A) * orbit act o (baseline k V G A) s₀ := by
  rw [← orbit_mul]
  exact freeze m v fun t _ e => by rw [grant,prize_eq e]

end Flip
end HH
