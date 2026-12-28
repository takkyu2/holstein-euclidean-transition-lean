module

public import Holstein.KeelVacancy
public import Holstein.KeelRates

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

structure Rich (j : d ≤ 3) (N L b : ℕ) [NeZero L] [NeZero N] (τ p : ℝ)
    (S : Trial ρ₀) [NeZero S.m] (v : ℝ) (P : Wall.Dist (Tri.Config d N L))
    : Prop extends Scene j N L b τ p S v where
  budget : 256*p ≤ Gas.Net.decay * cap b
  cold : 10000000*Trunk.rate b ≤ S.D.c
  thin : Interface j N L b τ p S v
  weight_eq : Marginal S v P
  few : Scarce ρ₀ S.D.c P

variable (h : Rich j N L b τ p S v P)
include h

theorem Rich.rare : Crest.Rare b (univ : Finset (Sample d L)) (marked j ρ₀)
    (mass j N τ p S v) :=
  Canopy.rare (X:=fun i : Sample d L => dark ρ₀ i.1) j (h.marks h.budget) h.thin

theorem Rich.bound (x : Sites d L) :
    invoice j N b τ p S v x ≤ ENNReal.ofReal (1/100) * total (L:=L) j N τ p S v 1 0 := by
  have a := h.rare.invoice j x
  have g := h.vacant h.weight_eq h.few x
  have z := loss_bound h.heat.cool h.cold
  refine le_trans ?_ (mul_le_mul_of_nonneg_right z bot_le)
  simp only [invoice,Deck.risk,add_mul,mul_assoc 2 (Crest.bill _ _ _),sum_add_distrib,
    ← mul_sum,factorLoss]
  rw [mul_assoc 2 (Crest.dust _)]
  exact add_le_add (mul_le_mul_of_nonneg_left a bot_le) g

end Keel
end HH
