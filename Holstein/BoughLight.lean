module

public import Holstein.BoughFull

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
theorem light (k : ℝ) (y : ∀ i, (z i).tilt = (k:ℂ))
    (r₀ : 0 < r) (r₁ : r ≤ Net.dilute) (j : ε * Board.charge S.D ≤ tolerance S.D r) :
    (grid v L).Light (note (streets d L) S z x) := by
  refine ⟨clear ..,fun A B w => divide _ _ _ _ x k y
    (Disjoint.mono_left ((grid v L).extend _) w) (isolated v w),?_⟩
  intro C
  rcases C.eq_empty_or_nonempty with rfl|g
  · simp only [clear,abs_one,card_empty,pow_zero,le_refl]
  exact ((mild v h e S a t z u m l C g r₀ (r₁.trans (by norm_num [Net.dilute])) j).size x).trans
    (pow_le_pow_left₀ r₀.le r₁ _)

end Bough
end HH
