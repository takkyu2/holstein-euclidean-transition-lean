module

public import Holstein.NeedleUnion
public import Holstein.SprigWheel

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}

def draw :=
  Bend.entry S (edge g A Y) (fun i => q i.1) (tags g A Y z)

theorem draw_union (h : Disjoint U W) (a : Disjoint (keys g A U) (keys g A W)) :
    draw g A (U ∪ W) S z q = draw g A U S z q * draw g A W S z q := by
  let e := Shard.patch a (keys_union g A U W)
  let d := Shard.patch h rfl
  have f (i) : Bend.Aligned e (blocks (edge g A U) (edge g A W) i) (edge g A (U ∪ W) (d i))
      (Sum.elim (fun j : ↥U => q j.1) (fun j : ↥W => q j.1) i)
      (q (d i).1) := by
    cases i <;> exact Or.inl ⟨rfl,rfl⟩
  rw [draw,Bend.rename S e d f]
  have y : tags g A (U ∪ W) z ∘ e = Sum.elim (tags g A U z) (tags g A W z) := by
    funext i;cases i <;> rfl
  rw [y,Bend.multiply];rfl

theorem draw_equal {B : Finset V}
    (h : ∀ i : E × Bool, i.1 ∈ Y → (endAt g i ∈ A ↔ endAt g i ∈ B)) :
    draw g A Y S z q = draw g B Y S z q := by
  have f (i : E × Bool) (a : i.1 ∈ Y) : key g A i = key g B i := by simp only [key,h _ a]
  have y : keys g B Y = keys g A Y :=
    image_congr (fun i a => (f _ (mem_product.mp a).1).symm)
  let e := liftEq y
  have d (i : ↥Y) : Bend.Aligned e (edge g B Y i) (edge g A Y (Equiv.refl _ i))
      (q i.1) (q (Equiv.refl ↥Y i).1) := by
    refine Or.inl ⟨Prod.ext (Subtype.ext (f (i.1,false) i.2)) (Subtype.ext (f (i.1,true) i.2)),?_⟩
    rfl
  rw [draw,Bend.rename S e (Equiv.refl _) d];rfl

end Bough
end HH
