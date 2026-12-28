module

public import Holstein.ReplicaClose

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V : Type} [DecidableEq V] {U W Z : Finset V}


def glue (e : U ∪ W = Z) : ↥U ⊕ ↥W → ↥Z :=
  Sum.elim (fun i => ⟨i.1,by rw [← e];exact mem_union_left _ i.2⟩)
    (fun i => ⟨i.1,by rw [← e];exact mem_union_right _ i.2⟩)

def patch (d : Disjoint U W) (e : U ∪ W = Z) : ↥U ⊕ ↥W ≃ ↥Z :=
  Equiv.ofBijective (glue e) (by
    subst Z
    constructor
    · rintro (⟨i,h⟩|⟨i,h⟩) (⟨j,k⟩|⟨j,k⟩) p <;>
        have f : i = j := congrArg Subtype.val p <;> subst j
      · rfl
      · exact (disjoint_left.mp d h k).elim
      · exact (disjoint_left.mp d k h).elim
      rfl
    rintro ⟨i,h⟩
    rcases mem_union.mp h with v|v
    · exact ⟨.inl ⟨i,v⟩,rfl⟩
    exact ⟨.inr ⟨i,v⟩,rfl⟩)

@[simp] theorem patch_left (d : Disjoint U W) (e : U ∪ W = Z) (i : ↥U) :
    (patch d e (.inl i)).val = i.val := rfl

@[simp] theorem patch_right (d : Disjoint U W) (e : U ∪ W = Z) (i : ↥W) :
    (patch d e (.inr i)).val = i.val := rfl

def liftEq (e : U = W) : ↥U ≃ ↥W where
  toFun i := ⟨i.1,e ▸ i.2⟩
  invFun i := ⟨i.1,e.symm ▸ i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Shard
end HH
