module

public import Holstein.SewLine

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


theorem line_mul (x y : W) (A B : Op (Ion K)) {f g : W → Bool} (e : f y = false) :
    line K x A f * line K y B g =
      Bundle.slot x A * Bundle.slot y B * trail K (mix f g) := by
  rw [line_eq,line_eq,Matrix.mul_assoc,← Matrix.mul_assoc (trail K f),
    trail_slot B e,Matrix.mul_assoc,trail_mul,Matrix.mul_assoc]

theorem line_comm {x y : W} (a : x ≠ y) (A B : Op (Ion K)) {f g : W → Bool}
    (e : f y = false) (d : g x = false) :
    line K x A f * line K y B g = line K y B g * line K x A f := by
  rw [line_mul _ _ _ _ e,line_mul _ _ _ _ d,(independent a A B).eq]
  have h : mix f g = mix g f := funext fun i => Bool.xor_comm _ _
  rw [h]

theorem line_insert {x y : W} (a : x ≠ y) (A B : Op (Ion K)) {f g : W → Bool}
    (e : f y = false) (d : g x = true) :
    line K x A f * line K y B g =
      line K x (A * Transition.parity K) f * line K y B (skip x g) := by
  rw [line_mul _ _ _ _ e,line_mul _ _ _ _ e,slot_mul,← trail_mul,← trail_mul,
    trail_out K x d]
  have b : trail K f * Bundle.slot x (Transition.parity K) =
      Bundle.slot x (Transition.parity K) * trail K f := by
    rw [trail,Transition.parity,at_diag,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1;funext i;exact mul_comm _ _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (trail K f),b,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Bundle.slot y B),(independent a.symm B _).eq,Matrix.mul_assoc]

end Sew
end HH
