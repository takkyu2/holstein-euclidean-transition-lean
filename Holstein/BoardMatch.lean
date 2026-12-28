module

public import Holstein.BoardPartition

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) {I J : Finset V} (A : Finset V) (d : Disjoint I J)


theorem match_inner (i : ↥(M.inner b I) ⊕ ↥(M.inner b J)) :
    Match (M.vp b A d) (blocks (M.graph b I A) (M.graph b J A) i)
      (M.graph b (I ∪ J) A (M.ep b d i)) := by
  cases i <;> exact Or.inl rfl

theorem match_ports (i : ↥(M.wires b I) ⊕ ↥(M.wires b J)) :
    M.wireAt b (I ∪ J) A (M.gp b d i) =
    M.vp b A d (Lock.halves (M.wireAt b I A) (M.wireAt b J A) i) := by
  cases i <;> rfl

theorem match_dye (z : V → Sew.Tag) :
    M.dye b (I ∪ J) A z ∘ M.vp b A d =
      Sum.elim (M.dye b I A z) (M.dye b J A z) := by
  funext i;cases i <;> rfl

end Shard.Board
end HH
