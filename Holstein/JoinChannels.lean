module

public import Holstein.JoinLink

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W)


abbrev Leads (G : Type) (m : ℕ) := G × Bool × Fin m × Bool × Bool

def endOf (S : Trial ρ₀) (a : Layout (Atom V S.m)) (l : Bool) (p : G → V) (i : Leads G S.m) :=
  arm S.K a l (p i.1,Bridge.chip (!l) i.2.1,i.2.2.1) i.2.2.2.1 i.2.2.2.2

theorem matching (l h : Bool) :
    (∑ i : Leads G S.m, tensor (endOf S a l p i) (endOf S b h q i)) =
      ∑ i, acrossCells S l h a b (p i) (q i) := by
  simp only [Fintype.sum_prod_type (α₁:=G),Fintype.sum_prod_type (α₁:=Bool),
    Fintype.sum_prod_type (α₁:=Fin S.m),endOf,acrossCells,joint]
  refine sum_congr rfl fun i _ => ?_
  cases l <;> cases h
  · exact Fintype.sum_equiv (⟨(!·),(!·),Bool.not_not,Bool.not_not⟩ : Equiv.Perm Bool)
      _ _ fun r => by cases r <;> rfl
  · exact Fintype.sum_equiv (⟨(!·),(!·),Bool.not_not,Bool.not_not⟩ : Equiv.Perm Bool)
      _ _ fun r => by cases r <;> rfl
  · rfl
  rfl

end Join
end HH
