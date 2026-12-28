module

public import Holstein.SheetTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Wall.Model Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
variable (p : Panel d N L a S v)


def blend (ρ₀ : Option Bool) {m K L : ℕ} (w : ℝ) (g : (Sites d L → Color) → ℝ)
    (x : Basis (Z8.Index d m L) K) :=
  ∑ c, serial ρ₀ w c x * g c

include p

theorem paint (c : Sites d L → Color) :
    (∑ y : Sites d L → Dial N, p.law.w (dialAt c y)) =
      Z8.sampleAt d S.m L S.t S.time (Z8.field S.m S.t (atU S v)) S.K
        (serial ρ₀ (wc S.D.x S.D.y) c) := by
  have z := exact_color S (show 2*S.m < N by have := p.sizeN;omega) p.hop p.sizeL v c
  simp_rw [share p] at z
  rw [← Complex.ofReal_sum,← Finset.mul_sum] at z
  unfold Z8.sampleAt
  dsimp only
  rw [eq_div_iff (part_pos ..).ne',mul_comm]
  exact Complex.ofReal_injective z

theorem readout (g : (Sites d L → Color) → ℝ) :
    p.law.avg (fun z => g (fun j => (z j).1)) =
      Z8.sampleAt d S.m L S.t S.time (Z8.field S.m S.t (atU S v)) S.K
        (blend ρ₀ (wc S.D.x S.D.y) g) := by
  have y : p.law.avg (fun z => g (fun j => (z j).1)) =
      ∑ c, (∑ y : Sites d L → Dial N, p.law.w (dialAt c y))*g c := by
    rw [Dist.avg,← Equiv.sum_comp (peel (Sites d L) N),Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => (Finset.sum_mul univ
      (fun y : Sites d L → Dial N => p.law.w (dialAt c y)) (g c)).symm
  rw [y]
  simp only [paint p,Z8.sampleAt,blend,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..

theorem bare {x y : Sites d L} (e : x ≠ y) :
    Z8.paired S.m S.t S.time (Z8.field S.m S.t (atU S v)) x y S.K =
      (quantum S.D.s.2)^2 * p.law.avg (align x y) := by
  have z := exact_pair S p.sizeN p.hop p.sizeL v e
  simp_rw [share p] at z
  have j := congrArg Complex.re z
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,re_wave] at j
  have g (t w : ℝ) : t * (Z S d L v * w) = Z S d L v * (w*t) := by ring
  simp_rw [g,← Finset.mul_sum] at j
  unfold Z8.paired
  have q := Period.radius_pos S.D
  rw [Period.Z] at j
  rw [div_eq_iff (part_pos ..).ne']
  rw [inv_pow,← div_eq_inv_mul,eq_div_iff (pow_pos q _).ne'] at j
  rw [← j,Dist.avg]
  ring

end Sheet
end HH
