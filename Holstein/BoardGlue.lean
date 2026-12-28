module

public import Holstein.BoardFace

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


theorem pair (t : 0 < S.t) :
    Fold.pairTrace (M.panel b A S z) (M.panel b B S z) =
      M.duo b M.centers A B S z := by
  rw [panel,panel,Join.reflect _ _ _ _ _ _ _ _ _ _ _ t,marked,marked]
  have g : ∀ i, Match (Equiv.refl _) (M.graph b M.centers A i)
      (M.graph b M.centers A (Equiv.refl _ i)) := fun _ => Or.inl rfl
  have k : ∀ i, Match (Equiv.refl _) (M.graph b M.centers B i)
      (M.graph b M.centers B (Equiv.refl _ i)) := fun _ => Or.inl rfl
  symm
  exact Join.rename S _ _ (M.wireAt b M.centers A) (M.wireAt b M.centers B) b b _ _
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (liftEq (M.all_wires b))
    g k (x:=M.allPort b A) (y:=M.allPort b B) (fun _ => rfl) (fun _ => rfl)

theorem glue (t : 0 < S.t) (h : M.Agree true M.centers A B) :
    Fold.pairTrace (M.panel true A S z) (M.panel false B S z) =
      raw M.g B M.Y S z := by
  rw [panel,panel,Join.reflect _ _ _ _ _ _ _ _ _ _ _ t,← whole_join]
  have k : ∀ i, Match (Equiv.refl _) (M.graph false M.centers B i)
      (M.graph false M.centers B (Equiv.refl _ i)) := fun _ => Or.inl rfl
  rw [Join.rename S _ _ _ _ _ _ _ _ (liftEq (M.same_pool true M.centers A B h)) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (M.same_graph true M.centers A B h) k (x:=M.allPort true A) (y:=M.allPort false B)
    (fun i => M.same_wire true M.centers A B h (liftEq (M.all_wires true) i)) (fun _ => rfl)]
  rfl

end Shard.Board
end HH
