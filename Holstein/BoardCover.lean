module

public import Holstein.BoardDuo

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) (I A : Finset V)


omit [DecidableEq E] in
theorem center_count : M.centers.card ≤ 2*M.Y.card := by
  unfold centers
  exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

omit [DecidableEq E] in
theorem covers {i : E × Bool} (e : i.1 ∈ M.Y) : M.boss (endAt M.g i) ∈ M.centers := by
  rw [centers,endAt]
  split
  · exact mem_union_right _ (mem_image.mpr ⟨_,e,rfl⟩)
  exact mem_union_left _ (mem_image.mpr ⟨_,e,rfl⟩)

omit [DecidableEq E] in
theorem all_inner {i : E} : i ∈ M.inner b M.centers ↔
    i ∈ M.Y ∧ M.side (M.g i).1 = b ∧ M.side (M.g i).2 = b := by
  rw [inner,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,
    fun h => ⟨h.1,h.2.1,h.2.2,M.covers (i:=(i,false)) h.1⟩⟩

omit [DecidableEq E] in
theorem all_wires : M.rim = M.wires b M.centers := by
  ext i;rw [wires,mem_filter]
  exact ⟨fun h => ⟨h,M.covers (i:=(i,M.dir b i)) (mem_filter.mp h).1⟩,And.left⟩

theorem all_pool {v : Peg V E} : v ∈ M.pool b M.centers A ↔
    v ∈ keys M.g A M.Y ∧ M.side (owner M.g v) = b := by
  rw [pool,mem_filter]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  obtain ⟨i,a,r,e⟩ := (mem_keys ..).mp h.1
  rw [← e,root]
  exact M.covers a

end Shard.Board
end HH
