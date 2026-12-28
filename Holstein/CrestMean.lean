module

public import Holstein.CrestAvg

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

theorem Law.mean {a z : Glow.Field d L → Glow.Field d L → ℝ≥0∞}
    {w : Glow.Field d L → Sites d L → ℝ≥0∞}
    (p : ∀ G, bounded G → Law b k (a G) (z G) (w G))
    (mz : ∀ D, Measurable (fun G => z G D))
    (mw : ∀ x, Measurable (fun G => w G x)) :
    Law b k (fun F => Sea.average (fun G => a G F))
      (fun D => Sea.average (fun G => z G D))
      (fun x => Sea.average (fun G => w G x)) := by
  constructor
  · intro x y F u h
    have j : Measurable (fun G => w G x + w G y) := (mw x).add (mw y)
    have q : Measurable (fun G => Rail.blur b k * z G 0) := measurable_const.mul (mz _)
    have r : Measurable (fun G => 2 * (w G x + w G y)) := measurable_const.mul j
    refine (average_mono (fun G e => (p G e).angle u h)).trans_eq ?_
    rw [Crest.add q r,Crest.scale (mz 0),Crest.scale j,Crest.add (mw x) (mw y)]
  intro D t
  have i : Measurable (fun G => z G D + z G (-D)) := (mz _).add (mz _)
  have q : Measurable (fun G => 2*z G 0) := measurable_const.mul (mz _)
  have r : Measurable (fun G => lengthSq D * z G 0) := measurable_const.mul (mz _)
  have g : Measurable (fun G => weighted D (w G)) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (mw j.1)
  have e : Measurable (fun G => lengthSq D * z G 0 + weighted D (w G)) := r.add g
  have m : Measurable (fun G => 6 * (lengthSq D * z G 0 + weighted D (w G))) :=
    measurable_const.mul e
  rw [← Crest.add (mz D) (mz (-D)),← Crest.scale i]
  refine (average_mono (fun G v => (p G v).twist t)).trans_eq ?_
  rw [Crest.add q m,Crest.scale (mz 0),Crest.scale e,Crest.add r g,Crest.scale (mz 0),roads mw]

end Crest
end HH
