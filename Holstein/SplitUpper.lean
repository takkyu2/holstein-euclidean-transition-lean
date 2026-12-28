module

public import Holstein.SplitTail

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Schur

open Word Matrix Flow Heat

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    {L : Layer I Y} {D t b : ℝ}


variable (p : Gap L D) (pos : 0 < t) (j : t ≤ 1) (w : (2+8*D)*t ≤ 1) (q : 0 < b)
include p pos j w q

theorem order_exp {u : Vec I} (y : mass u = 1) :
    exp (-(b/t^2)*ev u (hamAt L t)) ≤ exp (price D t b) *
    exp (-b*ev (u ∘ L.e) (effective L) + (-(b/t))*ev (remVec L u) (diagonal L.E)) := by
  have h := order p (u ∘ L.e) _ (rem_low L u) pos.le j w
  rw [show spread L.e (u ∘ L.e) + remVec L u = u by unfold remVec; abel] at h
  have a : 0 ≤ rate D := by unfold rate;have := p.hops.1;positivity
  have g := mul_le_mul_of_nonneg_left ((restrict_mass L.e.injective u).trans y.le)
    (show 0 ≤ rate D*t^3 by positivity)
  rw [← Real.exp_add,Real.exp_le_exp,price]
  field_simp
  linarith only [h,g]

theorem partition_upper [DecidableEq Y] (m : 2 ≤ b/t) :
    sumZ (hamAt L t) (b/t^2) ≤ exp (price D t b) *
      (sumZ (effective L) b + exp (-(b/t/4)) * ∑ i, exp (-L.E i)) := by
  let U := frame (hamAt L t)
  have a : Ortho U := (complete (hamAt_T p t)).1
  have f := effective_T p
  have g := complete f
  have l (i : I) := (order_exp p pos j w q (a.mass_eq i)).trans
    (mul_le_mul_of_nonneg_left (major f g L (a.mass_eq i) b t) (exp_pos _).le)
  refine (sum_le_sum (s:=univ) fun i _ => l i).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,low_sum a L _ g.1]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (high_sum p a m)) (exp_pos _).le

end Schur
end HH
