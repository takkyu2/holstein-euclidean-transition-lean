module

public import Holstein.SheetThermal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] [NeZero N] {a : Bool}
    {S : Run} [NeZero S.m] {u v : ℝ}
    (p : Panel d N L a S v)


open scoped Classical

theorem minority (p : Panel d N L true S v) (i : Sites d L) :
    p.law.prob (fun x => (x i).1 ≠ .sc) ≤ 6*tolerance S.D.c := by
  rw [Dist.prob_formula]
  refine le_trans (b:=∑ x, ∑ b : Color, exp (-S.D.c) * p.law.w (interchange true b i x)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    have q (b : Color) : 0 ≤ exp (-S.D.c) * p.law.w (interchange true b i x) :=
      mul_nonneg (exp_pos _).le (p.law.nn _)
    split
    · next j =>
      refine le_trans ?_ (single_le_sum (fun b _ => q b) (mem_univ (x i).1))
      exact thermal_lead p i x (by simpa [troubled,Tri.opposite,Macro.turn] using j)
    exact sum_nonneg fun b _ => q b
  rw [sum_comm]
  have q (b : Color) : (∑ x, exp (-S.D.c) * p.law.w (interchange true b i x)) =
      exp (-S.D.c) := by
    rw [← mul_sum,Equiv.sum_comp _ p.law.w,p.law.total,mul_one]
  rw [three,q,q,q,tolerance]
  have k := exp_le_exp.mpr (show -S.D.c ≤ -(S.D.c/10/2) by linarith only [p.cold])
  linarith only [k,exp_pos (-S.D.c)]

end Sheet
end HH
