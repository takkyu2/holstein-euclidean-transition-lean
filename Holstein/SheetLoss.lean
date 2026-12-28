module

public import Holstein.SheetReverse

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} [NeZero S.m] {v : ℝ}
open Bundle Join Replica Needle Product
open scoped Classical
variable (p : Panel d N L false S v)
    {A : Finset (Sites d L)} {x : Config d N L} {q r : Roads d L → ℂ}
    {φ : Sites d L → Bool}


theorem suppression (i j : Roads d L) {s : ℂ} (r : ‖s‖ ≤ 1/4) :
    ‖summed S N v (route s (Needle.probe i j false)) -
      summed S N v (route s (Needle.probe i j true))‖ ≤
      (2*overhead S.D 4) * p.marked.prob (onNet p.hi (-1) i.1 j.1) := by
  rw [summed,summed,← Equiv.sum_comp (Needle.flipAt p.hi (-1) i.1 j.1)
    (packet S v (route s (Needle.probe i j true))),← sum_sub_distrib,Dist.prob_formula,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun z _ => ?_)
  by_cases f : onNet p.hi (-1) i.1 j.1 z
  · rw [stay_put z f,ite_eq_left f]
    exact (norm_sub_le ..).trans ((add_le_add (bound p i j false r z)
      (bound p i j true r z)).trans_eq (by ring))
  rw [crossing p i j s z f,sub_self,norm_zero,ite_eq_right f,mul_zero]

include p in
theorem loss (i j : Roads d L) {s : ℂ} (r : ‖s‖ ≤ 1/4) :
    ‖summed S N v (route s (Needle.probe i j false)) -
      summed S N v (route s (Needle.probe i j true))‖ ≤
      (2*overhead S.D 4) * exp (-(Z8.sep i.1 j.1:ℝ)/4) := by
  have y := walk p (Z8.slow_sep p.sizeL j.1) i.1 j.1
  rw [show wind ρ₀ false = -1 by cases ρ₀ <;> rfl] at y
  exact (suppression p i j r).trans (mul_le_mul_of_nonneg_left (y.trans (damp _ _))
    (by unfold overhead;positivity))

end Sheet
end HH
