module

public import Holstein.BendPair
public import Holstein.ShardFull

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}


def onEdge (i : E) := if (g i).1 ∈ A then q i else 0

def stage :=
  Bend.entry S (edge g A Y) (fun i => onEdge g A q i.1) (tags g A Y z)

theorem stage_union (h : Disjoint U W) (a : Disjoint (keys g A U) (keys g A W)) :
    stage g A (U ∪ W) S z q = stage g A U S z q * stage g A W S z q := by
  let e := Shard.patch a (keys_union g A U W)
  let d := Shard.patch h rfl
  have f (i) : Bend.Aligned e (blocks (edge g A U) (edge g A W) i) (edge g A (U ∪ W) (d i))
      (Sum.elim (fun j : ↥U => onEdge g A q j.1) (fun j : ↥W => onEdge g A q j.1) i)
      (onEdge g A q (d i).1) := by
    cases i <;> exact Or.inl ⟨rfl,rfl⟩
  rw [stage,Bend.rename S e d f]
  have y : tags g A (U ∪ W) z ∘ e = Sum.elim (tags g A U z) (tags g A W z) := by
    funext i;cases i <;> rfl
  rw [y,Bend.multiply];rfl

theorem stage_equal {B : Finset V}
    (h : ∀ i : E × Bool, i.1 ∈ Y → (endAt g i ∈ A ↔ endAt g i ∈ B)) :
    stage g A Y S z q = stage g B Y S z q := by
  have f (i : E × Bool) (a : i.1 ∈ Y) : key g A i = key g B i := by simp only [key,h _ a]
  have y : keys g B Y = keys g A Y :=
    image_congr (fun i a => (f _ (mem_product.mp a).1).symm)
  let e := liftEq y
  have d (i : ↥Y) : Bend.Aligned e (edge g B Y i) (edge g A Y (Equiv.refl _ i))
      (onEdge g B q i.1) (onEdge g A q (Equiv.refl ↥Y i).1) := by
    refine Or.inl ⟨Prod.ext (Subtype.ext (f (i.1,false) i.2)) (Subtype.ext (f (i.1,true) i.2)),?_⟩
    have k : (g i.1).1 ∈ A ↔ (g i.1).1 ∈ B := h (i.1,false) i.2
    simp only [onEdge,Equiv.refl_apply,k]
  rw [stage,Bend.rename S e (Equiv.refl _) d];rfl

end Needle
end HH
