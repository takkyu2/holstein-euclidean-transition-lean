module

public import Holstein.KeelInterface

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Keel

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {d N L b : ℕ} [NeZero L] [NeZero N]
    {j : d ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites d L → Color} {D F : Glow.Field d L} {x y : Sites d L}
    {O : Glow.Field d L → ℝ≥0∞} {Q X : Finset (Sites d L)}
variable [NeZero S.m] (s : Scene j N L b τ p S v)
variable {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical

def Scarce (o : Option Bool) (c : ℝ) (P : Wall.Dist (Tri.Config d N L)) :=
  ∀ x : Sites d L, P.prob (fun t => x ∈ dark o (paint t)) ≤ 6*Tri.tolerance c

include s in
theorem Scene.vacant (m : Marginal S v P) (r : Scarce ρ₀ S.D.c P) (x : Sites d L) :
    (∑ i : Sample d L, Deck.fine (Arc.strength τ) (dark ρ₀ i.1) x * mass j N τ p S v i) ≤
      ENNReal.ofReal (Arc.strength τ) * ENNReal.ofReal (6*Tri.tolerance S.D.c) *
          ∑ i : Sample d L, mass j N τ p S v i := by
  simp only [Deck.fine,ite_mul,zero_mul,← mul_ite_zero,← mul_sum,← sum_filter]
  rw [s.prob m (fun a => x ∈ dark ρ₀ a),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (r x)) bot_le) bot_le

end Keel
end HH
