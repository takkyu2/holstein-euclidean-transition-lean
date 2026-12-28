module

public import Holstein.ReplicaScore

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Replica

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bridge Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]


structure Neat (g : E → V × V) : Prop where
  apart : ∀ i, (g i).1 ≠ (g i).2
  unique : ∀ i j, ((g i).1 = (g j).1 ∨ (g i).1 = (g j).2) →
    ((g i).2 = (g j).1 ∨ (g i).2 = (g j).2) → i = j

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F] in
theorem Neat.lift {g : E → V × V} {k : F → W × W} (n : Neat k) (u : V → W) (e : E ↪ F)
    (r : ∀ i, k (e i) = (u (g i).1,u (g i).2)) : Neat g where
  apart i d := n.apart (e i) (by rw [r,d])
  unique i j a b := e.injective (n.unique (e i) (e j)
    (by rw [r,r]; exact a.imp (congrArg u) (congrArg u))
    (by rw [r,r]; exact b.imp (congrArg u) (congrArg u)))

omit [Fintype E] [DecidableEq V] in
theorem orient {g : E → V × V} (n : Neat g) :
    ∃ f : E → Arc V, straight f (Sew.seq V) ∧ distinct f ∧
      ∀ i, Match (Equiv.refl V) (Sew.ends f i) (g i) := by
  have h (i : E) : ∃ v : Arc V, (v.direct = true ∧ v.amp = 1 ∧
      (Sew.seq V).front v.dst v.src = true) ∧ Match (Equiv.refl V) (v.src,v.dst) (g i) := by
    rcases lt_or_gt_of_ne (Twist.r_inj.ne (n.apart i)) with d|d
    · exact ⟨⟨_,_,n.apart i,true,1⟩,⟨rfl,rfl,decide_eq_true d⟩,Or.inl rfl⟩
    exact ⟨⟨_,_,(n.apart i).symm,true,1⟩,⟨rfl,rfl,decide_eq_true d⟩,Or.inr rfl⟩
  choose f hf cf using h
  refine ⟨f,fun i => hf i,?_,cf⟩
  intro i j u v
  have p := cf i
  have q := cf j
  simp only [Match,Equiv.refl_apply] at p q
  apply n.unique i j <;> rcases p with s|s <;> rcases q with t|t <;>
    rw [s,t] <;> simp only <;> tauto

omit [Fintype V] [DecidableEq V] in
theorem same_cost (D : Book ρ₀) (z : V → Sew.Tag) {g k : E → V × V}
    (p : ∀ i, Match (Equiv.refl V) (g i) (k i)) : price D k z = price D g z := by
  refine sum_congr rfl fun i _ => ?_
  rcases p i with h|h <;> rw [h]
  · rfl
  exact swap _ _ _

end Replica
end HH
