module

public import Holstein.WickWarp

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}

variable (a : Good v C)
include a

theorem Good.gauge (F : Glow.Field d L) (u : Loop.Chain d L ℤ) :
    ∃ n : Sites d L → ℤ, ∀ e ∈ incident C, warp C (F + Loop.lift u) e =
      warp C F e + (n (streets d L e).1 • (2*π) - n (streets d L e).2 • (2*π)) := by
  have q (x : Sites d L) :
      ∃ j : ℤ, x ∈ (grid v L).halo C → path C x (Loop.lift u) = j • (2*π) := by
    by_cases t : x ∈ (grid v L).halo C
    · obtain ⟨j,h⟩ := (a.way t).integral u
      exact ⟨j,fun _ => h⟩
    exact ⟨0,fun h => (t h).elim⟩
  choose n p using q
  refine ⟨n,fun e h => ?_⟩
  obtain ⟨i,j⟩ := both_near v h
  let b := n (streets d L e).1 - n (streets d L e).2
  have y : arc C e (Loop.lift u) = b • (2*π) := by
    rw [arc,AddMonoidHom.sub_apply,p _ i,p _ j,← sub_smul]
  have z : residual C e (Loop.lift u) = (u e.2 e.1-b) • (2*π) := by
    rw [residual,AddMonoidHom.sub_apply,turned,y,sub_smul (u e.2 e.1) b]
  rw [warp,warp,ite_eq_left h,ite_eq_left h,map_add,map_add,y,z,periodic,← sub_smul]
  change _ = _ + b • (2*π)
  abel

end Wick
end HH
