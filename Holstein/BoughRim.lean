module

public import Holstein.BoughStrip
public import Holstein.DoublePanel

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
variable (B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag)


theorem strip_self (q : ↥M.rim → ℂ) (t : 0 < S.t) (h : ∀ i, |(q i).im| ≤ 1/2) :
    Fold.pairTrace (M.armed A S z q) (M.armed A S z q) =
      M.twins true M.centers A A S z := by
  rw [armed,panel,Bend.strip_double _ _ _ _ _ _ t h,twins]
  have g : ∀ i, Match (Equiv.refl _) (M.graph true M.centers A i)
      (M.graph true M.centers A (Equiv.refl _ i)) := fun _ => Or.inl rfl
  symm
  exact Join.rename S _ _ _ _ true true _ _
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Equiv.prodCongr (liftEq (M.all_wires true)) (Equiv.refl Bool)) g g
    (x:=Bend.repeatPort (M.allPort true A)) (y:=Bend.repeatPort (M.allPort true A))
    (fun _ => rfl) (fun _ => rfl)

end Shard.Board
end HH
