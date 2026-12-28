module

public import Holstein.KeelPrice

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

theorem Scene.beam (a : Sites d L → Color) (u : Wick.Tiny D)
    (f : Sites d L → ℝ) (O : Glow.Field d L → ℝ≥0∞) :
    Rail.pos (bill S.D a 0) * Deck.sweep j τ p (weight S v a) (dark ρ₀ a) O (D+grad f) =
      O (D+grad f) * ENNReal.ofReal (truth S v a D f) := by
  have t := ((Gas.grid j L).healthy ((s.good a).seed (D+grad f)).toLight univ).1
  rw [Deck.sweep_eq (s.good a) u,s.value,ENNReal.ofReal_mul t.le,s.score a (D+grad f)]
  change Rail.pos _ * (_ * (_ * Deck.bond _ _ _)) = _ * (_ * Rail.pos _)
  rw [Rail.pos_add,Deck.bond]
  ac_rfl

theorem Scene.collect (a : Sites d L → Color) (u : Wick.Tiny D)
    {h : (Sites d L → ℝ) → ℝ} (z : ∀ f, 0 ≤ h f)
    (q : ∀ f, O (D+grad f) = ENNReal.ofReal (h f))
    (g : Fixed N (fun f => h f*truth S v a D f)) (f : Sites d L → ℝ) :
    (∑ t : Sites d L → Tri.Dial N, Rail.pos (bill S.D a 0) *
      Deck.sweep j τ p (weight S v a) (dark ρ₀ a) O (D+grad (f+angles t))) =
      ENNReal.ofReal (∑ t : Sites d L → Tri.Dial N, h (angles t)*truth S v a D (angles t)) := by
  rw [← g f,ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (z _) (s.pos _ _ _).le)]
  exact sum_congr rfl fun t _ => (s.beam a u _ _).trans (by rw [q,ENNReal.ofReal_mul (z _)])

end Keel
end HH
