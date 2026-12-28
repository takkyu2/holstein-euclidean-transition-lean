module

public import Holstein.KeelScene

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}
variable (s : Scene j N L b τ p S v)
include s

theorem Scene.score (a : Sites d L → Color) (F : Glow.Field d L) :
    bill S.D a F = bill S.D a 0 + Deck.score τ (Deck.inside (dark ρ₀ a)ᶜ) F := by
  rw [bill,bill,Deck.score,Deck.inside,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [lit,Bough.ordinary,Bridge.leading,PiLp.zero_apply,Real.cos_zero,s.scale,Arc.cost]
  split <;> ring

end Keel
end HH
