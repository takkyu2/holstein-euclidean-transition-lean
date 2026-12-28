module

public import Holstein.DoubleCut
public import Holstein.NeedleParts

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (A B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag)


def Outside (q : E → ℂ) :=
  ∀ i, M.side (M.g i).1 = M.side (M.g i).2 → q i = 0

def portPhase (q : E → ℂ) (i : ↥M.rim) :=
  if M.side (M.g i.1).1 then q i.1 else -q i.1

theorem full_fit (q : E → ℂ) (p : M.Outside q) (i) :
    Bend.Aligned (M.fullVertices A) (M.joinGraph A i) (edge M.g A M.Y (M.fullEdges i))
      (Bend.extra (M.portPhase q) i) (q (M.fullEdges i).1) := by
  rcases i with (i|i)|i
  · exact Or.inl ⟨rfl,p i.1 ((mem_filter.mp i.2).2.1.trans (mem_filter.mp i.2).2.2.1.symm)⟩
  · exact Or.inl ⟨rfl,p i.1 ((mem_filter.mp i.2).2.1.trans (mem_filter.mp i.2).2.2.1.symm)⟩
  have h (b) :
      M.fullVertices A
        (if b then Sum.inl (M.allPort true A i) else Sum.inr (M.allPort false A i)) =
        pin M.g A M.Y ⟨i.val,(mem_filter.mp i.2).1⟩ (M.dir b i.1) := by
    cases b <;> rfl
  have l : M.fullVertices A (Sum.inl (M.allPort true A i)) =
      pin M.g A M.Y ⟨i.val,(mem_filter.mp i.2).1⟩ (M.dir true i.1) := h true
  have r : M.fullVertices A (Sum.inr (M.allPort false A i)) =
      pin M.g A M.Y ⟨i.val,(mem_filter.mp i.2).1⟩ (M.dir false i.1) := h false
  let k : ↥M.Y := ⟨i.val,(mem_filter.mp i.2).1⟩
  change Bend.Aligned (M.fullVertices A) (.inl (M.allPort true A i),.inr (M.allPort false A i))
    (edge M.g A M.Y k) (M.portPhase q i) (q i.1)
  simp only [Bend.Aligned,portPhase,l,r,dir,edge]
  have f (x : Bool) :
      (pin M.g A M.Y k false,pin M.g A M.Y k true) =
        (pin M.g A M.Y k (!(x == true)),pin M.g A M.Y k (!(x == false))) ∧
        q i.1 = (if x then q i.1 else -q i.1) ∨
      (pin M.g A M.Y k false,pin M.g A M.Y k true) =
        (pin M.g A M.Y k (!(x == false)),pin M.g A M.Y k (!(x == true))) ∧
        q i.1 = -(if x then q i.1 else -q i.1) := by
    cases x
    · exact Or.inr ⟨rfl,(neg_neg _).symm⟩
    exact Or.inl ⟨rfl,rfl⟩
  exact f _

end Shard.Board
end HH
