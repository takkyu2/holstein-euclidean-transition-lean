module

public import Holstein.BoardCover
public import Holstein.BoardMany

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
theorem inner_disjoint :
    Disjoint (M.inner true M.centers) (M.inner false M.centers) := by
  simp only [disjoint_left,all_inner]
  grind

theorem cross_disjoint :
    Disjoint (M.inner true M.centers ∪ M.inner false M.centers) M.rim := by
  simp only [disjoint_left,mem_union,all_inner,rim,mem_filter]
  grind

theorem combine_edges :
    (M.inner true M.centers ∪ M.inner false M.centers) ∪ M.rim = M.Y := by
  ext i
  simp only [mem_union,all_inner,rim,mem_filter]
  grind

theorem pool_disjoint :
    Disjoint (M.pool true M.centers A) (M.pool false M.centers A) := by
  simp only [disjoint_left,all_pool]
  grind

theorem combine_pool :
    M.pool true M.centers A ∪ M.pool false M.centers A = keys M.g A M.Y := by
  ext i
  simp only [mem_union,all_pool]
  grind

def fullVertices := patch (M.pool_disjoint A) (M.combine_pool A)
def fullEdges :=
  (Equiv.sumCongr (patch M.inner_disjoint rfl) (Equiv.refl ↥(M.rim))).trans
    (patch M.cross_disjoint M.combine_edges)

def allPort := M.wireAt b M.centers A ∘ liftEq (M.all_wires b)

end Shard.Board
end HH
