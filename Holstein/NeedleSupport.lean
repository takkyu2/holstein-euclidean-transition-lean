module

public import Holstein.NeedleToken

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
variable (S : Trial ρ₀) (q : E → ℂ) {N : ℕ} (x : V → Tri.Spin N) (w : ℝ)


variable (z : V → Sew.Tag) {y : V → Sew.Tag} {r : E → ℂ}

theorem local_stage (h : ∀ i ∈ Y, z (g i).1 = y (g i).1 ∧ z (g i).2 = y (g i).2)
    (a : ∀ i, (g i).1 ∈ A → q i = r i) : stage g A Y S z q = stage g A Y S y r := by
  have j : onEdge g A q = onEdge g A r := by
    funext i
    simp only [onEdge]; split
    · exact a i ‹_›
    rfl
  rw [stage,stage,j]
  refine congrArg (Bend.entry S _ _) ?_
  funext v
  obtain ⟨i,t,b,f⟩ := (mem_keys ..).mp v.2
  rw [tags,tags,← f,root]
  cases b
  · exact (h i t).1
  exact (h i t).2

theorem local_share [Fintype E]
    (h : ∀ i ∈ touch g A, z (g i).1 = y (g i).1 ∧ z (g i).2 = y (g i).2)
    (a : ∀ i, (g i).1 ∈ A → q i = r i) : share g A S z q = share g A S y r := by
  rw [share,share,priced,priced,local_stage _ _ _ _ _ _ h a]
  refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
  have f : dyad g S z i = dyad g S y i :=
    raw_support _ _ _ _ _ fun j hj => by rw [mem_singleton.mp hj];exact h i hi
  simp only [tax,Shard.basic,(h i hi).1,(h i hi).2,f]

end Needle
end HH
