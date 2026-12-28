module

public import Holstein.KeelHigh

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

theorem base_amp (D : Book ρ₀) : exp (-2)/6 ≤ quantum D.s.2 := by
  unfold quantum
  linarith only [mul_lt_mul_of_pos_left D.latitude (exp_pos (-2))]

include h in
theorem Rich.bare (i : 0 < S.t) (e : x ≠ y) :
    Z8.paired S.m S.t S.time (Z8.field S.m S.t (atU S v)) x y S.K =
      (quantum S.D.s.2)^2 * P.avg (align x y) := by
  have g (f : Tri.Config d N L) :
      (tray S (v/Period.slope S.D) f:ℂ) * fullWeight S v f =
      ((Period.Z S d L v * P.w f:ℝ):ℂ) := by
    rw [← h.weight_eq f]
    exact (point_zero S v f).symm
  have z := exact_pair S h.large i h.side v e
  simp_rw [g] at z
  have j := congrArg Complex.re z
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,re_wave] at j
  have a (t w : ℝ) : t * (Period.Z S d L v * w) = Period.Z S d L v * (w*t) := by ring
  simp_rw [a,← Finset.mul_sum] at j
  unfold Z8.paired
  have r := Period.radius_pos S.D
  rw [Period.Z] at j
  rw [div_eq_iff (part_pos ..).ne']
  rw [inv_pow,← div_eq_inv_mul,eq_div_iff (pow_pos r _).ne'] at j
  rw [← j,Wall.Dist.avg]
  ring

end Keel
end HH
