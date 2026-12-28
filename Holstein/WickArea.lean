module

public import Holstein.WickBill
public import Holstein.TrunkRamp

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wick

open Period Gas Shard Glow Grove
variable {d L n : ℕ} [NeZero L] {v : d ≤ 3}
    {C A B Q M : Finset (Sites d L)} {x y z : Sites d L}
    {F D U V : Glow.Field d L} {e : Roads d L} {s h : ℝ}
    {P : Glow.Field d L →+ ℝ}
variable {p : ℝ} {w : (Roads d L → ℝ) → Finset (Sites d L) → ℝ}
    {k : ℝ} {Y : Finset (Sites d L)} {l : List (Grove.Token d L)}
    {I T : Finset (Roads d L)}

theorem step_sep (h : 3 ≤ L) (t : y ∈ (grid v L).stars x) (z : Sites d L) :
    Z8.sep y z ≤ Z8.sep x z+1 := by
  rcases mem_insert.mp t with rfl|m
  · omega
  rcases mem_union.mp m with r|r <;> obtain ⟨w,b,rfl⟩ := mem_image.mp r <;>
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
  · exact (Z8.sep_step h x z i).1
  exact (Trunk.nearby h x z i).1

theorem area_split (v : d ≤ 3) (h : 3 ≤ L) {t : Token d L} (a : t.Good k) (b : t.far Y) :
    (grid v L).apart t.core Y := by
  refine disjoint_left.mpr fun y j u => ?_
  obtain ⟨x,e,m⟩ := (grid v L).halo_mem.mp j
  have s := step_sep h m t.z
  have d := (a.domain x e).trans (outer_ge _)
  have g := b y u
  rw [Loop.reverse] at g
  have p : 0 < outer t.n := by unfold outer;positivity
  omega

theorem halo_side (a : (grid v L).apart A B) (u : C ⊆ A)
    (r : (grid v L).halo C ⊆ A ∪ B) : (grid v L).halo C ⊆ A :=
  fun _ t => (mem_union.mp (r t)).resolve_right (disjoint_left.mp a ((grid v L).near_subset u t))

end Wick
end HH
