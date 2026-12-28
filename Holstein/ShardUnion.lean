module

public import Holstein.ShardKey
public import Holstein.ShardPatch

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) {U W : Finset E}


theorem keys_union (U W : Finset E) :
    keys g A U ∪ keys g A W = keys g A (U ∪ W) := by
  ext v
  simp only [mem_union,mem_keys]
  grind

theorem separate (h : Disjoint U W)
    (a : ∀ i : E × Bool, i.1 ∈ U → endAt g i ∈ A → ∀ j : E × Bool, j.1 ∈ W →
      endAt g i ≠ endAt g j) :
    Disjoint (keys g A U) (keys g A W) := by
  refine disjoint_left.mpr fun v h₁ h₂ => ?_
  obtain ⟨i,u,b,rfl⟩ := (mem_keys ..).mp h₁
  obtain ⟨j,w,c,p⟩ := (mem_keys ..).mp h₂
  rcases key_eq g A p.symm with e|⟨e,t⟩
  · exact disjoint_left.mp h u ((Prod.mk.inj e).1.symm ▸ w)
  exact a (i,b) u t (j,c) w e

theorem raw_union (h : Disjoint U W) (a : Disjoint (keys g A U) (keys g A W)) :
    raw g A (U ∪ W) S z = raw g A U S z * raw g A W S z := by
  let e := patch a (keys_union g A U W)
  let d := patch h rfl
  have f (i) : Match e (blocks (edge g A U) (edge g A W) i) (edge g A (U ∪ W) (d i)) := by
    cases i <;> exact Or.inl rfl
  rw [raw,read_name S e d _ f]
  have y : tags g A (U ∪ W) z ∘ e = Sum.elim (tags g A U z) (tags g A W z) := by
    funext i;cases i <;> rfl
  rw [y,Join.multiply];rfl

theorem raw_equal {B : Finset V}
    (h : ∀ i : E × Bool, i.1 ∈ Y → (endAt g i ∈ A ↔ endAt g i ∈ B)) :
    raw g A Y S z = raw g B Y S z := by
  have f (i : E × Bool) (a : i.1 ∈ Y) : key g A i = key g B i := by simp only [key,h _ a]
  have y : keys g B Y = keys g A Y :=
    image_congr (fun i a => (f _ (mem_product.mp a).1).symm)
  let e := liftEq y
  have d (i : ↥Y) : Match e (edge g B Y i) (edge g A Y (Equiv.refl _ i)) :=
    Or.inl (Prod.ext (Subtype.ext (f (i.1,false) i.2)) (Subtype.ext (f (i.1,true) i.2)))
  rw [raw,read_name S e _ _ d];rfl

end Shard
end HH
