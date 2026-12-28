module

public import Holstein.FlipFreeze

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

def bare (k : ℝ) (U : Glow.Field d L → ℝ) (G : Glow.Field d L)
    (O : Glow.Field d L → ℝ≥0∞) (D : Glow.Field d L) :=
  ∑' s, atom k U G O D s

def price (b : ℕ) (C : Finset (Sites d L)) (x : Sites d L) (A : Finset (Sites d L)) :=
  pos (18 + 4300*Trunk.rate b*count C A - fare x A - (Trunk.rate b-18)*A.card)

def extract (A : Finset (Sites d L)) (s : Sample d L) : Block A × Sample d L :=
  (⟨Loop.trim s.1 A,marks_trim _ _⟩,clip A s)

omit [NeZero L] in
theorem extract_inj (A : Finset (Sites d L)) : Function.Injective (extract A) := by
  intro x y e
  have a : Loop.trim x.1 A = Loop.trim y.1 A := congrArg (fun p => p.1.val) e
  have h : clip A x = clip A y := congrArg Prod.snd e
  have i : x.1 - Loop.trim x.1 A = y.1 - Loop.trim y.1 A := congrArg Prod.fst h
  rw [a,sub_left_inj] at i
  have j := congrArg Prod.snd h
  exact Prod.ext i j

omit [NeZero L] in
theorem prize_le (b : ℕ) (C : Finset (Sites d L)) (x : Sites d L) (A : Finset (Sites d L))
    (q : Loop.Tile d L ℤ) :
    prize b q x A (count C A) ≤
      pos (18 + 4300*Trunk.rate b*count C A - fare x A - Trunk.rate b*A.card) *
        pos (-(Loop.bulk (Loop.trim q A):ℝ)) := by
  rw [prize,← pos_add]
  apply Rail.pos_mono
  unfold rescue
  have e := mul_le_mul_of_nonneg_right (rate_min b)
    (Nat.cast_nonneg (α:=ℝ) (Loop.bulk (Loop.trim q A)))
  linarith only [e,Nat.cast_nonneg (α:=ℝ) (Loop.bulk (Loop.trim q A))]

end Flip
end HH
