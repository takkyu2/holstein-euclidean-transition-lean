module

public import Holstein.KeelTap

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

include h

theorem Rich.origin (i : 0 < S.t) (F : Glow.Field d L) :
    Product.onReal (tap S v F) 0 = Period.Z S d L v := by
  rw [h.sample i,zero_smul]
  have a := h.weight_eq
  unfold Marginal at a
  simp_rw [a,← mul_sum,P.total,mul_one]

theorem Rich.sector (i : 0 < S.t) {a : ℝ} (l : Wick.Tiny (a • F))
    (z : Trunk.Probe (Arc.strength τ) (a • F)) :
    (1+Grove.gain (Arc.strength τ) (a • F)) * (2 * Product.onReal (tap S v F) a) ≤
      (2+12*‖a • F‖^2)*Period.Z S d L v := by
  have r : Product.onReal (tap S v F) (-a) = Product.onReal (tap S v F) a := by
    rw [Product.onReal,Complex.ofReal_neg,tap,Product.even_cut];rfl
  have g : 0 ≤ Product.onReal (tap S v F) a := by
    rw [h.sample i]
    exact sum_nonneg fun _ _ => h.nn ..
  have y : 0 ≤ Period.Z S d L v := (Macro.part_pos _ _).le
  have j := h.current z
  rw [Rail.tilt,h.twist l,← neg_smul,h.twist (by simpa [Wick.Tiny] using l),
    ← h.sample i,← h.sample i,r,← ENNReal.ofReal_add g g,← two_mul,
    ← ENNReal.ofReal_mul (add_nonneg zero_le_one (Rail.gain_nn h.heat.cool.pos.le _))] at j
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp j

end Keel
end HH
