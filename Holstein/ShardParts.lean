module

public import Holstein.ShardWeight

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
variable [Fintype E] {B : Finset V}


theorem trim_tax (d : Disjoint (touch g A) (touch g B)) :
    ∏ i ∈ touch g A, tax g (A ∪ B) S z i = ∏ i ∈ touch g A, tax g A S z i := by
  refine prod_congr rfl fun i h => ?_
  have a : (g i).1 ∉ B := fun j => disjoint_left.mp d h ((mem_touch ..).mpr (.inl j))
  simp only [tax,mem_union,a,or_false]

theorem components (d : Disjoint (touch g A) (touch g B)) :
    weight g (A ∪ B) S z = weight g A S z * weight g B S z := by
  have p : Disjoint (keys g (A ∪ B) (touch g A)) (keys g (A ∪ B) (touch g B)) := by
    refine separate _ _ d fun i u a j k e => ?_
    rcases mem_union.mp a with b|b
    · exact disjoint_left.mp d (touch_end g A (i:=j) (e ▸ b)) k
    exact disjoint_left.mp d u (touch_end g B b)
  have r := restrict g B S z d.symm
  have y := trim_tax g B S z d.symm
  rw [union_comm B A] at r y
  rw [weight,weight,weight,touch_add,total,total,total,raw_union _ _ _ _ d p,
    restrict _ _ _ _ d,r,prod_union d,trim_tax _ _ _ _ d,y,mul_mul_mul_comm]

omit [Fintype E] in
theorem raw_support {w : V → Sew.Tag} (h : ∀ i ∈ Y, z (g i).1 = w (g i).1 ∧ z (g i).2 = w (g i).2) :
    raw g A Y S z = raw g A Y S w := by
  refine congrArg (Sew.read S (edge g A Y)) ?_
  funext v
  obtain ⟨i,t,b,f⟩ := (mem_keys ..).mp v.2
  rw [tags,tags,← f,root]
  cases b
  · exact (h i t).1
  exact (h i t).2

theorem support {w : V → Sew.Tag}
    (h : ∀ i ∈ touch g A, z (g i).1 = w (g i).1 ∧ z (g i).2 = w (g i).2) :
    weight g A S z = weight g A S w := by
  rw [weight,weight,total,total,raw_support _ _ _ _ _ h]
  refine congrArg (_ * ·) ?_
  refine prod_congr rfl fun i hi => ?_
  have r : dyad g S z i = dyad g S w i :=
    raw_support _ _ _ _ _ fun j hj => by rw [mem_singleton.mp hj];exact h i hi
  simp only [tax,basic,(h i hi).1,(h i hi).2,r]

end Shard
end HH
