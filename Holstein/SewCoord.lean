module

public import Holstein.SewSystem

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


def change {I : Type} (e : X ≃ W) : (X → I) ≃ (W → I) where
  toFun s := s ∘ e.symm
  invFun t := t ∘ e
  left_inv s := by funext x; simp
  right_inv t := by funext x; simp

omit [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X] in
@[simp] theorem change_here {I : Type} (e : X ≃ W) (s : X → I) (x : X) :
    change e s (e x) = s x := by simp [change]

theorem change_slot {I : Type} [DecidableEq I] (e : X ≃ W) (x : X) (A : Op I) :
    rel (change e) (Bundle.slot (e x) A) = Bundle.slot x A := by
  ext s t
  simp only [rel_at,slot_place,patch]
  have b : (∀ w : W, w ≠ e x → change e s w = change e t w) ↔ ∀ i : X, i ≠ x → s i = t i := by
    symm
    exact e.forall_congr' fun i => by simp [change,Equiv.symm_apply_eq]
  simp only [b,change_here]

omit [DecidableEq W] [DecidableEq X] in
theorem change_trail (e : X ≃ W) (f : W → Bool) :
    rel (change e) (trail K f) = trail K (f ∘ e) := by
  rw [trail,trail,rel_diagonal]
  congr 1
  funext s
  exact Fintype.prod_equiv e.symm _ _ fun y => by simp [change]

theorem change_line (e : X ≃ W) (x : X) (A : Op (Ion K)) (f : W → Bool) :
    rel (change e) (line K (e x) A f) = line K x A (f ∘ e) := by
  rw [line_eq,line_eq,rel_mul,change_slot,change_trail]

theorem change_mode (e : X ≃ W) (o : Layout W) (x : X) (γ : Bool) :
    rel (change e) (mode K o (e x) γ) = mode K (o.pull e.toEmbedding) x γ := by
  rw [mode,change_line];rfl

omit [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X] in
theorem rel_T (e : X ≃ W) (A : Op W) : rel e Aᵀ = (rel e A)ᵀ := rfl

omit [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X] in
theorem rel_plus (e : X ≃ W) (A B : Op W) : rel e (A+B) = rel e A + rel e B := rfl

theorem change_hop (e : X ≃ W) (o : Layout W) (x y : X) :
    rel (change e) (hopMode K o (e x) (e y)) = hopMode K (o.pull e.toEmbedding) x y := by
  simp only [hopMode,rel_sum,rel_plus,rel_mul,rel_T,change_mode]

end Sew
end HH
