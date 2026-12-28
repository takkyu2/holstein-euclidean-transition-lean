module

public import Holstein.DrumRestore
public import Holstein.KeelPair

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped Matrix.Norms.Operator ComplexConjugate ENNReal
open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge HH.Bundle Transition Relay Sew Period Glow Wall.Model
variable {ρ₀ : Option Bool} {N L b : ℕ} [NeZero L] [NeZero N]
    {j : 2 ≤ 3} {v p τ : ℝ} {S : Trial ρ₀}
    {a : Sites 2 L → Color} {D F : Glow.Field 2 L} {x y : Sites 2 L}
    {O : Glow.Field 2 L → ℝ≥0∞} {Q X : Finset (Sites 2 L)}
variable [NeZero S.m]
variable {P : Wall.Dist (Tri.Config 2 N L)}
open scoped Classical
open Keel

def fee (j : 2 ≤ 3) (N : ℕ) (τ p : ℝ) (S : Trial ρ₀) (v : ℝ) (x y : Sites 2 L) :=
  ∑ i : Keel.Sample 2 L, penalty j (dark ρ₀ i.1) x y * Keel.mass j N τ p S v i

def cost (o : Option Bool) (P : Wall.Dist (Tri.Config 2 N L)) (x y : Sites 2 L) :=
  P.prob (fun t => linked (by decide) (dark o (paint t)) x y)

variable (s : Keel.Scene j N L b τ p S v) (e : cold (Arc.strength τ))
include s e

omit [NeZero S.m] [NeZero N] in
theorem accrual (i : Keel.Sample 2 L) :
    Limited (fun F => segment j N τ p S v i.1 i.2 (Wave.defect F) 0)
      (Keel.mass j N τ p S v i)
      (fun x => Deck.risk b (Arc.strength τ) (marked j ρ₀ i) (dark ρ₀ i.1) x *
        Keel.mass j N τ p S v i)
      (fun x y => penalty j (dark ρ₀ i.1) x y * Keel.mass j N τ p S v i) := by
  have t := (piece (s.good i.1) s.side s.heat e (dark ρ₀ i.1) i.2).scale (Keel.factor N S v i.1)
  simp only [mul_left_comm (Keel.factor N S v i.1) (Deck.risk _ _ _ _ _),
    mul_left_comm (Keel.factor N S v i.1) (penalty _ _ _ _)] at t
  exact t

omit [NeZero S.m] [NeZero N] in
theorem accrue :
    Limited (fun F => Keel.total (L:=L) j N τ p S v (Wave.defect F) 0)
      (Keel.total (L:=L) j N τ p S v 1 0) (invoice j N b τ p S v) (fee j N τ p S v) :=
  Limited.join (s₁:=(univ : Finset (Keel.Sample 2 L))) fun i _ => accrual s e i

omit e in
theorem fee_eq (m : Marginal S v P) (x y : Sites 2 L) :
    fee j N τ p S v x y = 2 * (ENNReal.ofReal (cost ρ₀ P x y) *
      Keel.total (L:=L) j N τ p S v 1 0) := by
  simp only [fee,penalty,ite_mul,zero_mul,← mul_ite_zero,← mul_sum,← sum_filter]
  rw [s.prob m (fun a => linked j (dark ρ₀ a) x y)]
  rfl

end Drum
end HH
