module

public import Holstein.BundleEquiv

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bundle

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port

variable {V X I : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I]


def flat (V X I : Type) : (V → X → I) ≃ (V × X → I) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] [Fintype X] [Fintype I] [DecidableEq I] in
theorem flat_update (v : V) (x : X) (s t : V → X → I) :
    Function.update (flat V X I s) (v,x) (t v x) = flat V X I t ↔
      Function.update s v (t v) = t ∧ Function.update (s v) x (t v x) = t v := by
  change Function.update (flat V X I s) (v,x) (flat V X I t (v,x)) = flat V X I t ↔ _
  rw [patch (flat V X I s) (flat V X I t) (v,x),patch s t v,patch (s v) (t v) x]
  constructor
  · intro h
    exact ⟨fun w d => funext (fun y => h (w,y) (by simp [d])),
      fun y d => h (v,y) (by simp [d])⟩
  rintro ⟨f,g⟩ ⟨w,y⟩ p
  by_cases d : w=v
  · subst w;exact g y (by simpa using p)
  exact congrFun (f w d) y

omit [Fintype I] in
theorem flat_slot {R : Type} [CommSemiring R] (v : V) (x : X) (A : Matrix I I R) :
    rel (flat V X I) (slot (v,x) A) = slot v (slot x A) := by
  ext s t
  rw [rel_at,slot_place,slot_place,slot_place]
  change (if Function.update (flat V X I s) (v,x) (t v x) = flat V X I t then
    A (s v x) (t v x) else 0) = _
  simp only [flat_update,ite_and]

theorem tensor_link (e : Transition.Link V) (A B : Op I) :
    Transition.place e (tensor A B) = slot e.x A * slot e.y B := by
  apply Matrix.mulVec_injective
  funext u i
  rw [← mulVec_mulVec,Transition.place,(Transition.pair_law I e).app,tensor_app,as_embed,
    as_embed,(place_law e.x).app]
  simp only [(place_law e.y).app]
  conv_rhs => unfold mulVec dotProduct
  simp only [Transition.pair,Transition.changePair,Transition.both,Function.update_of_ne e.sep.symm,
    mulVec,dotProduct]

end Bundle
end HH
