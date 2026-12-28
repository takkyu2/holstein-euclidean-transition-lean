module

public import Holstein.CrestBill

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

theorem Frame.law (f : Frame b τ R M I) :
    Law b (Arc.strength τ) (fun F => thermal τ R I (Wave.defect F) 0)
      (thermal τ R I 1) (fun x => bill b M x * thermal τ R I 1 0) := by
  have a := Law.mean f.pool (f.meas ∅) f.debt
  have t := a.bound f.amount
  have e := f.charge (show Continuous (1 : Glow.Field d L → ℝ≥0∞) from continuous_const)
    (periodic_one _ _)
  apply Law.cancel (constant_pos f.rule.pos f.rule.cool.pos I).ne' (constant_finite τ I)
  constructor
  · intro x y F q h
    simpa only [e,f.charge (Wave.defect_cont F) (periodic_angle q)] using t.angle q h
  intro D w
  simpa only [e] using t.twist w

end Crest
end HH
