module

public import Holstein.BoughSweep

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard Period
variable {ρ₀ : Option Bool} {d L : ℕ} [NeZero L] (v : d ≤ 3) (h : 3 ≤ L) (e : 600 ≤ L)
    (S : Trial ρ₀) (a : 2 ≤ d) (t : 0 < S.t)
    (z : Period.Sites d L → Sew.Tag) {ε : ℝ} (u : Accurate S ε)
    (m : Within (radius S.D) z) (l : ∀ i, (z i).angle = 0)
variable {r : ℝ} (x : Period.Roads d L → ℝ)

include v h e a t u m l in
theorem mixed (C : Finset (Sites d L)) (r₀ : 0 ≤ r) (r₁ : r ≤ 1)
    (j : ε * Board.charge S.D ≤ Fold.accuracy (Shard.background S.D) r) :
    ‖mob (fun A => bare (streets d L) A S z (fun i => (x i:ℂ))) C‖ ≤ r^C.card := by
  obtain ⟨σ,b,R,y,p,g⟩ := Seam.centers v e C
  refine Fold.subweight _ y g r₀ r₁ (bg_ge S.D) ?_
  intro A w
  have H : 0 < Shard.background S.D := zero_lt_one.trans_le (bg_ge _)
  exact sweep v h e S a t z u m l p x (union_subset (w.trans sdiff_subset) y)
    (by positivity) j

end Bough
end HH
