module

public import Holstein.WickSum
public import Holstein.WickRegion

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
variable {p : ℝ} {w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}
    {k : ℝ} {Y : Finset (Sites d L)} {l : List (Grove.Token d L)}
    {I T : Finset (Roads d L)}

theorem Faithful.smooth (f : Faithful v p w) (h : 3 ≤ L)
    (m : (grid v L).halo Q ⊆ M) (k : ℝ) : Melt.Smooth k M (energy v p w Q) := by
  refine ⟨?_,?_,?_,f.sum_chord Q,f.sum_lip Q,?_⟩
  · intro F u
    exact sum_congr rfl fun _ t => f.cyclic (member t) F u
  · exact continuous_finsetSum _ fun _ t => f.cont (member t)
  · intro F
    exact sum_congr rfl fun _ _ => f.even F
  intro Y l t g I y x j a u b
  have r (C) (z : C ∈ (grid v L).pieces Q) :
      Wave.rect (term p w C) x j u = 0 :=
    f.sep (member z) h t (((grid v L).near_subset ((grid v L).piece.mp z).1).trans
      (m.trans g)) y _ _ a _ b
  simpa only [Wave.rect,energy,sum_sub_distrib,sum_add_distrib] using sum_eq_zero r

end Wick
end HH
