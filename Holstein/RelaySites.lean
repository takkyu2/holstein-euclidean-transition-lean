module

public import Holstein.TransferBasis

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Relay

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m K : ℕ}
    (D : Book ρ₀) (a : V → Color) (θ : V → ℝ)


abbrev Atom (V : Type) (m : ℕ) := V × Site (Fin m)
abbrev Bonds (V E : Type) (m : ℕ) := (V × Edge (Fin m)) ⊕ (E × Bool × Fin m)

def inside (v : V) (e : Edge (Fin m)) : Link (Atom V m) :=
  ⟨(v,left e),(v,right e),fun h => lr e e (Prod.mk.inj h).2,true,1⟩

def crossing (e : Arc V) (b : Bool) (j : Fin m) : Link (Atom V m) :=
  ⟨(e.src,b,j),(e.dst,chip e.direct b,j),fun h => e.diff (Prod.mk.inj h).1,e.direct,e.amp⟩

def wire (m : ℕ) (g : E → Arc V) : Bonds V E m → Link (Atom V m)
  | .inl (v,e) => inside v e
  | .inr (i,b,j) => crossing (g i) b j

def distinct (g : E → Arc V) := ∀ i j,
  ((g i).src = (g j).src ∨ (g i).src = (g j).dst) →
  ((g i).dst = (g j).src ∨ (g i).dst = (g j).dst) → i = j

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem wire_simple {g : E → Arc V} (r : distinct g) (m : ℕ) : Simple (wire m g) := by
  rintro (⟨v,s,t⟩|⟨i,b,x⟩) (⟨w,p,q⟩|⟨j,d,y⟩) <;>
    simp only [wire,inside,crossing,left,right,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
      Bool.true_eq_false,Bool.false_eq_true,and_false,false_and,false_or,or_false]
  · tauto
  · have := (g j).diff
    grind
  · have := (g i).diff
    grind
  intro a c
  have eq := r i j (a.imp And.left And.left) (c.imp And.left And.left)
  subst j
  have := (g i).diff
  grind

end Relay
end HH
