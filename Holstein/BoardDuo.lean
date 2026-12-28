module

public import Holstein.BoardMatch

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) {I J : Finset V} (A : Finset V) (d : Disjoint I J)
variable (B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag)


def duo (I : Finset V) (A B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag) :=
  duet S b b (M.graph b I A) (M.graph b I B) (M.wireAt b I A) (M.wireAt b I B)
    (M.dye b I A (tint (!b) z)) (M.dye b I B (tint b z))

include d in
theorem divide : M.duo b (I ∪ J) A B S z = M.duo b I A B S z * M.duo b J A B S z := by
  rw [duo,Join.rename S _ _ _ _ b b _ _ (M.vp b A d) (M.vp b B d)
    (M.ep b d) (M.ep b d) (M.gp b d)
    (M.match_inner b A d) (M.match_inner b B d)
    (M.match_ports b A d) (M.match_ports b B d),
    match_dye,match_dye,Lock.product]
  rfl

theorem localize {C D : Finset V} (h : M.Agree b I A C) (k : M.Agree b I B D) :
    M.duo b I A B S z = M.duo b I C D S z := by
  symm
  rw [duo,Join.rename S _ _ _ _ b b _ _
    (liftEq (M.same_pool b I A C h)) (liftEq (M.same_pool b I B D k))
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (M.same_graph b I A C h) (M.same_graph b I B D k)
    (M.same_wire b I A C h) (M.same_wire b I B D k)]
  rfl

end Shard.Board
end HH
