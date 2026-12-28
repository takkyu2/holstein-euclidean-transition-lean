module

public import Holstein.CrestBundle
public import Holstein.CrestMean
public import Holstein.CrestRent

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

theorem Frame.meas (f : Frame b τ R M I) (C : Finset (Sites d L)) (D : Glow.Field d L) :
    Measurable (bundle τ R I C 1 D) :=
  Finset.measurable_sum _ fun T _ => slice_meas f.rule.pos f.smooth.cyclic f.smooth.cont
    (show Continuous (1 : Glow.Field d L → ℝ≥0∞) from continuous_const) (periodic_one _ _)
    (optionAt I T C) D

theorem Frame.debt (f : Frame b τ R M I) (x : Sites d L) :
    Measurable (fun G => surcharge b τ R M I G x) :=
  Finset.measurable_sum _ fun C _ => measurable_const.mul (measurable_const.mul (f.meas C 0))

theorem Frame.pieces (f : Frame b τ R M I) (e : Continuous O) (u : periodic O)
    (C : Finset (Sites d L)) (D : Glow.Field d L) :
    Sea.average (bundle τ R I C O D) = Melt.pieces τ R I C O D :=
  join Iᶜ.powerset (fun T => slice_meas f.rule.pos f.smooth.cyclic f.smooth.cont
    e u (optionAt I T C) D)

theorem Frame.charge (f : Frame b τ R M I) (e : Continuous O) (u : periodic O)
    (D : Glow.Field d L) :
    Sea.average (bundle τ R I ∅ O D) = Melt.constant τ I * thermal τ R I O D :=
  (f.pieces e u ∅ D).trans (Melt.compact f.rule.pos f.rule.cool.pos
    f.smooth.cyclic f.smooth.cont e u I D)

theorem Frame.refund (f : Frame b τ R M I) (C : Finset (Sites d L)) :
    Sea.average (bundle τ R I C 1 0) ≤ Rail.pos ((3+2*b)*(foot C).card) *
      (Melt.constant τ I * thermal τ R I 1 0) := by
  rw [f.pieces (show Continuous (1 : Glow.Field d L → ℝ≥0∞) from continuous_const)
    (periodic_one _ _)]
  exact vacant f.rule.pos f.rule.strength f.rule.cool.hi f.smooth.cyclic f.smooth.cont I C

end Crest
end HH
