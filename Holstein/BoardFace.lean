module

public import Holstein.BoardBanks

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
variable (B : Finset V)
variable (S : Trial ρ₀) (z : V → Sew.Tag)


def panel : Fold.Side (Leads ↥(M.rim) S.m) :=
  Join.face S b (Sew.seq _) (M.graph b M.centers A) (M.allPort b A) (M.dye b M.centers A z)

def joinGraph :=
  attached (M.graph true M.centers A) (M.graph false M.centers A)
    (M.allPort true A) (M.allPort false A)

theorem attach_match (i) :
    Match (M.fullVertices A) (M.joinGraph A i) (edge M.g A M.Y (M.fullEdges i)) := by
  rcases i with (i|i)|i
  · exact Or.inl rfl
  · exact Or.inl rfl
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
  change Match (M.fullVertices A) (.inl (M.allPort true A i),.inr (M.allPort false A i))
    (edge M.g A M.Y k)
  simp only [Match,l,r,dir,edge]
  have f (x : Bool) :
      (pin M.g A M.Y k false,pin M.g A M.Y k true) =
        (pin M.g A M.Y k (!(x == true)),pin M.g A M.Y k (!(x == false))) ∨
      (pin M.g A M.Y k false,pin M.g A M.Y k true) =
        (pin M.g A M.Y k (!(x == false)),pin M.g A M.Y k (!(x == true))) := by
    cases x
    · exact Or.inr rfl
    exact Or.inl rfl
  exact f _

theorem whole_join :
    duet S true false (M.graph true M.centers A) (M.graph false M.centers A)
      (M.allPort true A) (M.allPort false A) (M.dye true M.centers A z)
      (M.dye false M.centers A z) = raw M.g A M.Y S z := by
  rw [raw,read_name S _ _ _ (M.attach_match A)]
  have h : tags M.g A M.Y z ∘ M.fullVertices A =
      Sum.elim (M.dye true M.centers A z) (M.dye false M.centers A z) := by
    funext i;cases i <;> rfl
  rw [h,joinGraph,Join.link S (Sew.seq _) (Sew.seq _)]

end Shard.Board
end HH
