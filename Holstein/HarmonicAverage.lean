module

public import Holstein.HarmonicExact
public import Holstein.PairLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]

open Wall Wall.Model Tri

def align (x y : Sites d L) (f : Config d N L) :=
  Real.cos (arg (f y).2 - arg (f x).2)

omit [NeZero L] [NeZero N] in
theorem re_wave (x y : Sites d L) (f : Config d N L) :
    (waveField (dipole x y) f).re = align x y f := by
  rw [wave_pair,wave,align,Complex.exp_re]
  simp

theorem bare_average (R : Run) [NeZero R.m] (s : 2*(R.m+1) < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    {b : d ≤ 3} {f : Gas.Activities d N L} (a : Gas.Diagram R.D.c b (Gas.activities f))
    (i : Realized R f) (u : ℝ) (p : u ∈ zone (32*R.D.c))
    {x y : Sites d L} (e : x ≠ y) :
    Z8.paired R.m R.t R.time (Z8.field R.m R.t (atU R u)) x y R.K =
      (quantum R.D.s.2)^2 * (law R.D.meet (Gas.remainder b (Gas.activities f)) u).avg (align x y) := by
  have z := exact_pair R s ht h u e
  simp_rw [tray_run,share_trace R (show 2*R.m < N by omega) r h ht a i u p] at z
  have j := congrArg Complex.re z
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,re_wave] at j
  have g (t w : ℝ) : t * (Z R d L u * w) = Z R d L u * (w*t) := by ring
  simp_rw [g,← Finset.mul_sum] at j
  unfold Z8.paired
  have v := radius_pos R.D
  rw [Z] at j
  rw [div_eq_iff (part_pos ..).ne']
  rw [inv_pow,← div_eq_inv_mul,eq_div_iff (pow_pos v _).ne'] at j
  rw [← j,Dist.avg]
  ring

end Period
end HH
