module

public import Holstein.CrestLaw

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Crest

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip Sea Melt
variable {d L b n m : ℕ} [NeZero L] {q : Loop.Tile d L ℤ}
    {x y z : Sites d L} {l : List (Sites d L)}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ : ℝ} {u v : Loop.Chain d L ℤ}
variable {i j : Roads d L} {r : List (Roads d L)}
    {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {r₀ : Roads d L → Mode} {R : Glow.Field d L → ℝ}
variable {Y Z : Finset (Sites d L)} {p : Roads d L → Mode}
variable {a a' z₀ z₁ : Glow.Field d L → ℝ≥0∞} {w w' : Sites d L → ℝ≥0∞}
    {α : Type} {s : Finset α} {c : ℝ≥0∞}
    {f g : α → Glow.Field d L → ℝ≥0∞} {r₁ : α → Sites d L → ℝ≥0∞}

section
omit [NeZero L]

theorem add (p : Measurable O) (q : Measurable P) :
    Sea.average (fun F => O F + P F) = Sea.average O + Sea.average P := by
  let f := fun b : Bool => if b then O else P
  have m : ∀ b, Measurable (f b) := by rintro (_|_);exact q;exact p
  simpa [f,Sea.average] using circle_sum (Sea.cube d L) m 0

theorem scale (p : Measurable O) (c : ℝ≥0∞) :
    Sea.average (fun F => c*O F) = c*Sea.average O :=
  circle_mul _ p _ _

theorem join (s : Finset α) (m : ∀ i, Measurable (f i)) :
    Sea.average (fun F => ∑ i ∈ s, f i F) = ∑ i ∈ s, Sea.average (f i) :=
  circle_fin _ _ m _

theorem roads {w : Glow.Field d L → Sites d L → ℝ≥0∞}
    (h : ∀ x, Measurable (fun G => w G x)) (D : Glow.Field d L) :
    Sea.average (fun G => weighted D (w G)) =
      weighted D (fun x => Sea.average (fun G => w G x)) := by
  let f := fun (e : Roads d L) (G : Glow.Field d L) => ENNReal.ofReal ((D e)^2) * w G e.1
  have m : ∀ i, Measurable (f i) := fun i => measurable_const.mul (h i.1)
  exact (join univ m).trans (sum_congr rfl fun i _ => scale (h i.1) _)

end

end Crest
end HH
