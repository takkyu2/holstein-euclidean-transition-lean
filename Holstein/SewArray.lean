module

public import Holstein.SewSystem

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}
variable {E F : Type} [Fintype E] [Fintype F]


def row (o : Layout V) (p : Layout X) : Layout (V × X) where
  front i j := if i.1=j.1 then p.front i.2 j.2 else o.front i.1 j.1
  self _ := by simp [p.self]
  opp := by
    rintro ⟨v,x⟩ ⟨w,y⟩ d
    by_cases e : v=w
    · subst w
      simpa only [↓reduceIte] using p.opp x y (fun h => d (by rw [h]))
    simp only [e,Ne.symm e,↓reduceIte]
    exact o.opp v w e

def order (o : Layout V) (m : ℕ) := row o (standard (Fin m))

omit [Fintype V] in
theorem first (o : Layout V) (v : V) (e : Edge (Fin m)) :
    (order o m).front (inside v e).y (inside v e).x = true := by
  simp [order,row,standard,inside,before,left,right]

omit [Fintype V] in
theorem second (o : Layout V) (e : Arc V) (s : o.front e.dst e.src = true)
    (b : Bool) (j : Fin m) :
    (order o m).front (crossing e b j).y (crossing e b j).x = true := by
  simp only [order,row,Relay.crossing,e.diff.symm,↓reduceIte,s]

def straight (g : E → Arc V) (o : Layout V) : Prop :=
  ∀ i, (g i).direct = true ∧ (g i).amp = 1 ∧ o.front (g i).dst (g i).src = true

def ends (g : E → Arc V) (i : E) := ((g i).src,(g i).dst)

def routes (m : ℕ) {g : E → Arc V} {o : Layout V} (a : straight g o) : Paths m g
  | .inl (v,e) => along (order o m) (inside v e) (first o v e)
  | .inr (i,b,j) => along (order o m) (crossing (g i) b j) (second o _ (a i).2.2 b j)

end Sew
end HH
