module

public import Holstein.WickSmooth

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
variable {r : ℝ}

include v h e a t u m l in
theorem faithful (k : ℝ) (y : ∀ i, (z i).tilt = (k:ℂ)) (r₀ : 0 < r)
    (r₁ : 2*r ≤ Net.dilute)
    (j : ε * Board.charge S.D ≤ tolerance S.D (Net.dilute*r)) :
    Wick.Faithful v r (note (streets d L) S z) := by
  have w := Net.dilute_pos
  have ds : Net.dilute ≤ 1 := by norm_num [Net.dilute]
  have i : Net.dilute*r ≤ r := mul_le_of_le_one_left r₀.le ds
  have g : Net.dilute*r ≤ Net.dilute := i.trans (by linarith only [r₁,r₀])
  have q (C : Finset (Sites d L)) (n : C.Nonempty) :=
    mild v h e S a t z u m l C n (mul_pos w r₀) (g.trans ds) j
  refine ⟨fun b => ⟨light v h e S a t z u m l b k y (mul_pos w r₀) g j,
    r₀,r₁,fun C n _ => ?_⟩,fun C b => q C b.filled,
    fun b C => sound _ C S z b k y l,fun C b f n => shift _ C S z b n f⟩
  exact ((q C n).size b).trans (pow_le_pow_left₀ (mul_pos w r₀).le i _)

end Bough
end HH
