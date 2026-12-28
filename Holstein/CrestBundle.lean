module

public import Holstein.CrestSum
public import Holstein.CrestReturn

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

structure Frame (b : ℕ) (τ : ℝ) (R : Glow.Field d L → ℝ)
    (M : Finset (Sites d L)) (I : Finset (Roads d L)) : Prop where
  rule : Rule b τ
  low : 2 ≤ d
  high : d ≤ 3
  side : 3 ≤ L
  all : I ⊆ foot M
  smooth : Smooth (Arc.strength τ) M R

def bundle (τ : ℝ) (R : Glow.Field d L → ℝ) (I : Finset (Roads d L))
    (C : Finset (Sites d L)) (O : Glow.Field d L → ℝ≥0∞) (D G : Glow.Field d L) :=
  ∑ T ∈ Iᶜ.powerset, sliceAt τ R (optionAt I T C) O D G

theorem Frame.each (f : Frame b τ R M I) (e : bounded G) (T : Finset (Roads d L)) :
    Law b (Arc.strength τ)
      (fun F => sliceAt τ R (optionAt I T ∅) (Wave.defect F) 0 G)
      (fun D => sliceAt τ R (optionAt I T ∅) 1 D G) (returns b τ R M I T G) := by
  have s := f.smooth.scene f.rule f.low f.high f.side f.all T e
  let z := Flip.bare (Arc.strength τ) (Melt.energy τ R (optionAt I T ∅)) (centers (optionAt I T ∅) G)
  have t : Law b (Arc.strength τ) (fun F => z (Wave.defect F) 0) (z 1)
      (reward b (Arc.strength τ) (crowd M T) (centers (optionAt I T ∅) G) (coolOff τ R I T)) :=
    ⟨fun u v => s.correlation u v,fun w => s.response w⟩
  exact t.scale (marks τ (optionAt I T ∅) G)

theorem Frame.pool (f : Frame b τ R M I) (G : Glow.Field d L) (e : bounded G) :
    Law b (Arc.strength τ) (fun F => bundle τ R I ∅ (Wave.defect F) 0 G)
      (fun D => bundle τ R I ∅ 1 D G) (surcharge b τ R M I G) := by
  have t := Law.join (s:=Iᶜ.powerset) (fun T _ => f.each e T)
  exact t.bound (returns_le f.rule e R M I)

end Crest
end HH
