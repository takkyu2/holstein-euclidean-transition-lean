module

public import Holstein.BoardPins

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (b : Bool) (I A : Finset V)
variable (B : Finset V)


def Agree := ∀ v, M.holds b I v → (v ∈ A ↔ v ∈ B)

omit [DecidableEq E] in
theorem same_key (h : M.Agree b I A B) {i : E × Bool} (d : M.holds b I (endAt M.g i)) :
    key M.g A i = key M.g B i := by
  simp only [key,h _ d]

theorem same_pool (h : M.Agree b I A B) : M.pool b I A = M.pool b I B := by
  suffices s : ∀ U W, M.Agree b I U W → M.pool b I U ⊆ M.pool b I W from
    Subset.antisymm (s A B h) (s B A fun v d => (h v d).symm)
  intro U W f k y
  obtain ⟨i,t,r,rfl⟩ := (mem_keys ..).mp (mem_filter.mp y).1
  have v := (mem_filter.mp y).2
  rw [root] at v
  rw [M.same_key b I U W f v]
  exact M.pin_in b I W t v

theorem same_graph (h : M.Agree b I A B) (i : ↥(M.inner b I)) :
    Match (liftEq (M.same_pool b I A B h)) (M.graph b I A i)
      (M.graph b I B (Equiv.refl _ i)) := by
  have v := M.link _ _ i.2
  exact Or.inl (Prod.ext
    (Subtype.ext (M.same_key b I A B h (i:=(i.1,false)) v.2.1).symm)
    (Subtype.ext (M.same_key b I A B h (i:=(i.1,true)) v.2.2).symm))

theorem same_wire (h : M.Agree b I A B) (i : ↥(M.wires b I)) :
    M.wireAt b I B (Equiv.refl _ i) =
      liftEq (M.same_pool b I A B h) (M.wireAt b I A i) :=
  Subtype.ext (M.same_key b I A B h (i:=(i.1,M.dir b i.1)) (M.place b I i.2).2).symm

end Shard.Board
end HH
