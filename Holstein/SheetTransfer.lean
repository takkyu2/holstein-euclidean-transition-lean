module

public import Holstein.SheetPlate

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
theorem bounded (p : Panel d N L a S v) :
    (large p 0).LocalBound (32*S.D.c) := by
  refine ⟨by linarith [p.cold],fun x => ?_,fun i j => cost_limit S.D.meet _ _ _,?_⟩
  · change |0*_ + p.logF x| ≤ _
    rw [zero_mul,zero_add]
    exact (p.cap x).trans (by linarith [p.cold])
  intro A x y t
  exact ((guard p 0).edge _ _ _ t).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith [p.cold]) (Nat.cast_nonneg _)))

omit [NeZero N] [NeZero S.m] in
theorem separate (p : Panel d N L a S v) (z : ℝ) (x : Config d N L) :
    (large p z).energy univ x = (large p 0).energy univ x +
      ∑ i, z * Wall.Model.signal (x i).1 := by
  rw [large,large,Period.score p.sizeL,Period.score p.sizeL]
  simp only [zero_mul,sum_sub_distrib,sum_const_zero]
  ring

def good (a : Bool) : Color := if a then .sc else .cp

theorem pays {a : Bool} (p : 2500*u ≤ Macro.turn a v) (c : 1000000 ≤ u)
    {i : Color} (j : Tri.opposite (Macro.turn a 1) i) {b : ℝ} (h : |b| ≤ 3) :
    (v+b)*Wall.Model.signal i + 2000*u ≤ (v+b)*Wall.Model.signal (good a) := by
  rw [abs_le] at h
  cases a <;> cases i <;> norm_num [Macro.turn,good,Tri.opposite,Wall.Model.signal] at * <;> linarith

omit [NeZero N] [NeZero S.m] in
theorem trade (p : Panel d N L a S v) (q : 2500*S.D.c ≤ Macro.turn a u) (i : Sites d L)
    (x y : Config d N L) (e : Same {i}ᶜ x y)
    (k : Tri.opposite (Macro.turn a 1) (x i).1) (f : (y i).1 = good a) :
    (large p (u+v)).energy univ x ≤ (large p (u+v)).energy univ y - 50000 := by
  have t := (large p 0).erase_cost (bounded p) (axes_bound p.hi L) e
  rw [card_singleton,Nat.cast_one] at t
  have z : ∑ j ∈ univ.erase i, (u+v)*Wall.Model.signal (x j).1 =
      ∑ j ∈ univ.erase i, (u+v)*Wall.Model.signal (y j).1 :=
    sum_congr rfl fun j h => by rw [e _ (by simpa using (mem_erase.mp h).1)]
  rw [separate p _ x,separate p _ y,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => (u+v) * Wall.Model.signal (y j).1) (mem_univ i),z,f]
  linarith only [t,p.cold,pays q p.cold k p.view.span]

end Sheet
end HH
