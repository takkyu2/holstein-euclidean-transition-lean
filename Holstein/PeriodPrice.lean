module

public import Holstein.PeriodLedger
public import Holstein.MixedCells

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {d N L : ℕ} [NeZero N] [NeZero L]


open Wall Wall.Model Tri

def fullWeight (R : Trial ρ₀) (u : ℝ) (x : Tri.Config d N L) :=
  Sew.read R (streets d L) (styleU R.D u ∘ x)

def base (R : Run) (N d L : ℕ) (u : ℝ) :=
  size (Sites d L) * (offsetW R N d + fieldBase R.D*u)

theorem boltzmann (R : Run) (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s)
    (h : 3 ≤ L) (E : Tri.Correction d N L) (u : ℝ) (x : Tri.Config d N L)
    (a : fullWeight R u x =
      ↑(exp (totalW R.D x) * exp (∑ i, E u (shiftSite i x)))) :
    (massW R (u / slope R.D) x : ℂ) * fullWeight R u x =
      ↑(exp (base R N d L u) * exp ((ensemble R.D.meet E u).energy univ x)) := by
  rw [a,← Complex.ofReal_mul,ledger R r,score h R.D,← exp_add,← exp_add,← exp_add]
  unfold base
  congr 2
  ring

theorem partition_match (R : Run) [NeZero R.m] (s : 2*R.m < N)
    (r : R.D.r = Ratio d R.D.c R.D.x R.D.y R.D.s) (h : 3 ≤ L) (ht : 0 < R.t)
    (E : Tri.Correction d N L) (u : ℝ)
    (a : ∀ x, fullWeight R u x =
      ↑(exp (totalW R.D x) * exp (∑ i, E u (shiftSite i x)))) :
    Z R d L u = exp (base R N d L u) *
      normZ ((ensemble R.D.meet E u).energy univ) (fun _ => True) := by
  apply Complex.ofReal_injective
  rw [partition R s ht h d,normZ,Finset.mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [share,ite_eq_left trivial]
  exact boltzmann R r h E u x (a x)

end Period
end HH
