module

public import Holstein.SewHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


/-- Only the relative order of two different sites matters for the CAR. -/
structure Layout (W : Type) where
  front : W → W → Bool
  self : ∀ i, front i i = false
  opp : ∀ i j, i ≠ j → sign (front i j) = -sign (front j i)

def standard (X : Type) [Fintype X] : Layout (Site X) where
  front i j := before j i
  self i := before_self i
  opp _ _ n := before_opposite n.symm

def seq (W : Type) [Fintype W] : Layout W where
  front i j := decide (rank j < rank i)
  self i := by simp
  opp i j n := by
    rcases lt_or_gt_of_ne (Twist.r_inj.ne n) with h|h <;> simp [h,not_lt_of_ge h.le,sign]

def Layout.pull (o : Layout W) (e : X ↪ W) : Layout X where
  front i j := o.front (e i) (e j)
  self _ := o.self _
  opp _ _ h := o.opp _ _ (e.injective.ne h)

def delta (o p : Layout W) (i j : W) := sign (o.front i j) * sign (p.front i j)

omit [Fintype W] [DecidableEq W] in
theorem sym (o p : Layout W) (i j : W) : delta o p i j = delta o p j i := by
  by_cases h : i=j
  · rw [h]
  rw [delta,delta,o.opp i j h,p.opp i j h,neg_mul_neg]

omit [Fintype W] [DecidableEq W] in
theorem refl (o p : Layout W) (i : W) : delta o p i i = 1 := by
  rw [delta,o.self,p.self,sign_mul]

omit [Fintype W] [DecidableEq W] in
theorem unit (o p : Layout W) (i j : W) : delta o p i j * delta o p i j = 1 := by
  rw [delta,mul_mul_mul_comm,sign_mul,sign_mul,one_mul]

def factor (o p : Layout W) (s : State W K) := Twist.gauge (delta o p) (flags s)

omit [DecidableEq W] in
theorem fac_sq (o p : Layout W) (s : State W K) :
    factor o p s * factor o p s = 1 := Twist.gauge_sq (unit o p) _

end Sew
end HH
