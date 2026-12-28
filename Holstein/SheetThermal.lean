module

public import Holstein.SheetExchange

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


open Wall.Model

omit [NeZero N] [NeZero S.m] in
theorem thermal_cost (p : Panel d N L a S v) (q : 2500*S.D.c ≤ Macro.turn a u) (i : Sites d L)
    (x y : Config d N L) (e : Same {i}ᶜ x y)
    (k : Tri.opposite (Macro.turn a 1) (x i).1) (f : (y i).1 = good a) :
    (large p (u+v)).energy univ x ≤ (large p (u+v)).energy univ y - S.D.c := by
  have t := (large p 0).erase_cost (bounded p) (axes_bound p.hi L) e
  rw [card_singleton,Nat.cast_one] at t
  have z : ∑ j ∈ univ.erase i, (u+v)*Wall.Model.signal (x j).1 =
      ∑ j ∈ univ.erase i, (u+v)*Wall.Model.signal (y j).1 :=
    sum_congr rfl fun j h => by rw [e _ (by simpa using (mem_erase.mp h).1)]
  rw [separate p _ x,separate p _ y,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => (u+v) * Wall.Model.signal (y j).1) (mem_univ i),z,f]
  linarith only [t,p.cold,pays q p.cold k p.view.span]

theorem thermal_lead (p : Panel d N L a S v) (i : Sites d L) (x : Config d N L)
    (e : i ∈ troubled (Macro.turn a 1) x) :
    p.law.w x ≤ exp (-S.D.c) * p.law.w (interchange a (x i).1 i x) := by
  classical
  obtain ⟨z,j,r⟩ := (show Atlas.Bias d a S.D from p.view.choice)
  have t := thermal_cost p j i x _ (intact i x a (x i).1) (mem_filter.mp e).2 (change_site i x a)
  rw [large_law p r,law_price,law_price,← exp_add,exp_le_exp]
  unfold large at t
  linarith

end Sheet
end HH
