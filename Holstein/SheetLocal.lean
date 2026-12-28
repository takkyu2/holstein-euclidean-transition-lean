module

public import Holstein.SheetCharge

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro Phase Port Bridge Relay Sew Period Shard Wall Tri Gas Web

variable {d N L : ℕ} [NeZero L] {ρ₀ : Option Bool} {a : Bool}
    {S : Trial ρ₀} {v : ℝ} (p : Panel d N L a S v)


def Panel.logF (p : Panel d N L a S v) : Config d N L → ℝ :=
  localLog (grid p.hi L) (localF S v)

theorem Panel.cap (p : Panel d N L a S v) (x : Config d N L) : |p.logF x| ≤ 1 :=
  Gas.log_cap _ p.light x

theorem Panel.support (p : Panel d N L a S v) (x y : Config d N L) (C)
    (e : Same ((grid p.hi L).halo C) x y) : localF S v x C = localF S v y C := by
  refine mob_eq (fun B g => Shard.around S x p.hi v B ?_)
  exact fun j q => e j (biUnion_subset_biUnion_of_subset_left (grid p.hi L).stars g q)

theorem Panel.border (p : Panel d N L a S v) (A) (x y : Config d N L) (e : Same A x y) :
    (∑ i ∈ A, p.logF (shiftSite i x)) ≤
      (∑ i ∈ A, p.logF (shiftSite i y)) + (fence A (Wall.Model.axes d L)).card :=
  Gas.log_collar A (axes_bound p.hi L) p.light p.support e

theorem Panel.half (p : Panel d N L a S v) (x : Config d N L) :
    p.logF (Tri.turn N ∘ x) = p.logF x := by
  unfold Panel.logF localLog Gas.average
  refine congrArg (· / size (Sites d L)) (sum_congr rfl fun i _ => ?_)
  exact congrArg (fun k => Net.price k i ((grid p.hi L).order i))
    (congrArg mob (Shard.half _ S (shiftSite (-i) x) v))

theorem Panel.log_sum (p : Panel d N L a S v) (x : Config d N L) :
    ∑ i, p.logF (shiftSite i x) = log (Net.partition (localF S v x) univ) := by
  refine reassemble _ _ _ fun g => ?_
  have h : Net.partition (localF S v (shiftSite g x)) univ = Net.partition (localF S v x) univ := by
    simp only [Net.partition,localF,activities,recover,formula,relocate S x p.lo]
  rw [← h]
  exact (grid p.hi L).series (p.light _)

end Sheet
end HH
