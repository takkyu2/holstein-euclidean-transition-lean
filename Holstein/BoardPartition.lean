module

public import Holstein.BoardLocal

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) {I J : Finset V} (A : Finset V) (d : Disjoint I J)


theorem pool_union (I J : Finset V) :
    M.pool b I A ∪ M.pool b J A = M.pool b (I ∪ J) A := by
  ext v;simp only [pool,mem_union,mem_filter];tauto

theorem inner_union (I J : Finset V) :
    M.inner b I ∪ M.inner b J = M.inner b (I ∪ J) := by
  ext i;simp only [inner,mem_union,mem_filter];tauto

theorem wires_union (I J : Finset V) :
    M.wires b I ∪ M.wires b J = M.wires b (I ∪ J) := by
  ext i;simp only [wires,mem_union,mem_filter];tauto

include d in
theorem pool_sep : Disjoint (M.pool b I A) (M.pool b J A) :=
  disjoint_left.mpr fun _ a c =>
    disjoint_left.mp d (mem_filter.mp a).2.2 (mem_filter.mp c).2.2

include d in
omit [DecidableEq E] in
theorem inner_sep : Disjoint (M.inner b I) (M.inner b J) :=
  disjoint_left.mpr fun _ a c =>
    disjoint_left.mp d (mem_filter.mp a).2.2.2 (mem_filter.mp c).2.2.2

include d in
omit [DecidableEq E] in
theorem wires_sep : Disjoint (M.wires b I) (M.wires b J) :=
  disjoint_left.mpr fun _ a c =>
    disjoint_left.mp d (mem_filter.mp a).2 (mem_filter.mp c).2

def vp := patch (M.pool_sep b A d) (M.pool_union b A I J)
def ep := patch (M.inner_sep b d) (M.inner_union b I J)
def gp := patch (M.wires_sep b d) (M.wires_union b I J)

end Shard.Board
end HH
