module

public import Holstein.KeelAverage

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
variable [NeZero S.m]
variable {P : Wall.Dist (Tri.Config d N L)}
open scoped Classical
variable (h : Rich j N L b τ p S v P)

theorem amount (q t : ℝ) (r : 0 ≤ t) :
    2*ENNReal.ofReal t + 6*(ENNReal.ofReal (q^2)*ENNReal.ofReal t +
      ENNReal.ofReal (q^2)*(ENNReal.ofReal (1/100)*ENNReal.ofReal t)) ≤
      ENNReal.ofReal ((2+12*q^2)*t) := by
  have a : ENNReal.ofReal (1/100)*ENNReal.ofReal t ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left a bot_le)) bot_le)) ?_
  rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_ofNat (n:=6),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_mul (sq_nonneg q),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

include h in
theorem Rich.current (z : Trunk.Probe (Arc.strength τ) D) :
    Rail.tilt (Arc.strength τ) D * (total j N τ p S v 1 D + total j N τ p S v 1 (-D)) ≤
      ENNReal.ofReal ((2+12*‖D‖^2)*Period.Z S d L v) := by
  have q := (h.law.bound h.bound).twist z
  have a : total (L:=L) j N τ p S v 1 0 = ENNReal.ofReal (Period.Z S d L v) := h.volume h.weight_eq
  rw [Flip.weighted_const,a] at q
  exact q.trans (amount _ _ (Macro.part_pos _ _).le)

end Keel
end HH
