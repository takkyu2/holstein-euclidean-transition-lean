module

public import Holstein.JoinTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X I : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] [DecidableEq I]


def L (W : Type) (x : V × X) : (V ⊕ W) × X := (Sum.inl x.1,x.2)
def R (V : Type) (x : W × X) : (V ⊕ W) × X := (Sum.inr x.1,x.2)

def apartSites (V W X : Type) : (V × X) ⊕ (W × X) ≃ (V ⊕ W) × X where
  toFun := Sum.elim (L W) (R V)
  invFun := fun s => Sum.elim (fun v => Sum.inl (v,s.2)) (fun w => Sum.inr (w,s.2)) s.1
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨v|w,x⟩ <;> rfl

def cut (V W X I : Type) : (V × X → I) × (W × X → I) ≃ ((V ⊕ W) × X → I) where
  toFun s := fun x => Sum.elim (fun v => s.1 (v,x.2)) (fun w => s.2 (w,x.2)) x.1
  invFun s := (s ∘ L W,s ∘ R V)
  left_inv s := rfl
  right_inv s := by funext x;rcases x with ⟨v|w,y⟩ <;> rfl

omit [Fintype V] [Fintype W] [Fintype X] [DecidableEq V] [DecidableEq W]
    [DecidableEq X] [DecidableEq I] in
@[simp] theorem cut_L (s : (V × X → I) × (W × X → I)) (x : V × X) :
    cut V W X I s (L W x) = s.1 x := rfl

omit [Fintype V] [Fintype W] [Fintype X] [DecidableEq V] [DecidableEq W]
    [DecidableEq X] [DecidableEq I] in
@[simp] theorem cut_R (s : (V × X → I) × (W × X → I)) (x : W × X) :
    cut V W X I s (R V x) = s.2 x := rfl

omit [DecidableEq V] [DecidableEq W] [DecidableEq X] in
@[to_additive]
theorem prod_cut {A : Type} [CommMonoid A] (f : (V ⊕ W) × X → A) :
    ∏ i, f i = (∏ v, f (L W v)) * (∏ w, f (R V w)) := by
  rw [← Equiv.prod_comp (apartSites V W X) f,Fintype.prod_sum_type];rfl

end Join
end HH
