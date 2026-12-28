module

public import Holstein.JoinOrder
public import Holstein.JoinSlot

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}


omit [DecidableEq V] [DecidableEq W] [DecidableEq X] in
theorem trails (K : ℕ) (f : (V ⊕ W) × X → Bool) :
    rel (cut V W X (Ion K)) (trail K f) =
      tensor (trail K (f ∘ L W)) (trail K (f ∘ R V)) := by
  rw [trail,trail,trail,rel_diagonal,ten_diag]
  congr 1
  funext i
  rw [stringOf,prod_cut]
  rfl

theorem line_L (K : ℕ) (x : V × X) (A : Op (Ion K)) (f : (V ⊕ W) × X → Bool) :
    rel (cut V W X (Ion K)) (Sew.line K (L W x) A f) =
      tensor (Sew.line K x A (f ∘ L W)) (trail K (f ∘ R V)) := by
  rw [line_eq,rel_mul,slot_L,trails,ten_mul,Matrix.one_mul,line_eq]

theorem line_R (K : ℕ) (x : W × X) (A : Op (Ion K)) (f : (V ⊕ W) × X → Bool) :
    rel (cut V W X (Ion K)) (Sew.line K (R V x) A f) =
      tensor (trail K (f ∘ L W)) (Sew.line K x A (f ∘ R V)) := by
  rw [line_eq,rel_mul,slot_R,trails,ten_mul,Matrix.one_mul,line_eq]

omit [DecidableEq V] in
theorem blank (K : ℕ) :
    trail K (fun _ : V => false) = 1 := by
  rw [trail,← diagonal_one]
  congr 1
  funext i
  simp [stringOf]

theorem mode_L (a : Layout (V × X)) (b : Layout (W × X)) (x : V × X) (γ : Bool) :
    rel (cut V W X (Ion K)) (mode K (both a b) (L W x) γ) =
      tensor (mode K a x γ) 1 := by
  rw [mode,line_L]
  change tensor (mode K a x γ) (trail K fun _ : W × X => false) = _
  rw [blank]

theorem mode_R (a : Layout (V × X)) (b : Layout (W × X)) (x : W × X) (γ : Bool) :
    rel (cut V W X (Ion K)) (mode K (both a b) (R V x) γ) =
      tensor (P (V × X) K) (mode K b x γ) := by
  rw [mode,line_R];rfl

end Join
end HH
