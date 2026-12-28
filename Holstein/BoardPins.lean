module

public import Holstein.BoardData

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) (I A : Finset V)


theorem pin_in {i : E} {r : Bool} (u : i ∈ M.Y) (v : M.holds b I (endAt M.g (i,r))) :
    key M.g A (i,r) ∈ M.pool b I A := by
  apply mem_filter.mpr
  exact ⟨key_mem _ _ _ u,by rw [root];exact v⟩

def wireAt (i : ↥(M.wires b I)) : ↥(M.pool b I A) :=
  ⟨key M.g A (i.1,M.dir b i.1),M.pin_in b I A (M.place b I i.2).1 (M.place b I i.2).2⟩

def graph (i : ↥(M.inner b I)) : ↥(M.pool b I A) × ↥(M.pool b I A) :=
  let p := M.link b I i.2
  (⟨key M.g A (i.1,false),M.pin_in b I A p.1 p.2.1⟩,
   ⟨key M.g A (i.1,true),M.pin_in b I A p.1 p.2.2⟩)

def dye (z : V → Sew.Tag) (v : ↥(M.pool b I A)) := z (owner M.g v.1)

theorem graph_neat (n : Neat M.g) : Neat (M.graph b I A) :=
  n.lift (fun v => owner M.g v.1) (Function.Embedding.subtype (· ∈ M.inner b I))
    (by intro i;simp [graph,endAt])

theorem core_fee (D : Book ρ₀) (z : V → Sew.Tag) :
    Replica.price D (M.graph b I A) (M.dye b I A z) =
      ∑ i ∈ M.inner b I, basic M.g D z i := by
  simp only [Replica.price,graph,dye,root,endAt,Bool.false_eq_true,↓reduceIte]
  exact sum_attach _ (basic M.g D z)

theorem at_wire (z : V → Sew.Tag) (i : ↥(M.wires b I)) :
    M.dye b I A z (M.wireAt b I A i) = z (M.port b i.1) := by
  rw [dye,wireAt,root];rfl

theorem marked (l : Bool) (z : V → Sew.Tag) :
    tint l (M.dye b I A z) = M.dye b I A (tint l z) := by
  cases l <;> rfl

end Shard.Board
end HH
