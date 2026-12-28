module

public import Holstein.LockProduct

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Replica

open Word Matrix Heat Flow Macro Phase Port Bridge Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (a : Layout (V × X)) (b : Layout (W × X)) (l : Bool) (x : V × X) (y : W × X)


def firstLine (W : Type) (f : V × X → Bool) : (V ⊕ W) × X → Bool
  | (.inl v,i) => f (v,i)
  | (.inr _,_) => false

def lastLine (V : Type) (g : W × X → Bool) : (V ⊕ W) × X → Bool
  | (.inl _,_) => false
  | (.inr v,i) => g (v,i)

def echo (x : V × X) (y : W × X) (t : ℝ) : Transition.Link ((V ⊕ W) × X) :=
  ⟨L W x,R V y,(fun e => by cases (Prod.mk.inj e).1),false,t⟩

def via (t : ℝ) : Route (echo x y t) where
  hand := l
  tail := Sew.mix (firstLine W (outer a l x)) (lastLine V (outer b l y))
  dropX := by simp [echo,L,Sew.mix,firstLine,lastLine,outer,a.self]
  dropY := by simp [echo,R,Sew.mix,firstLine,lastLine,outer,b.self]

theorem arm_first (r γ : Bool) :
    rel (cut V W X (Ion K)) (Sew.line K (L W x) (legAt K l r γ)
      (firstLine W (outer a l x))) = tensor (arm K a l x r γ) 1 := by
  rw [line_L]
  change tensor (arm K a l x r γ) (trail K fun _ : W × X => false) = _
  rw [blank]

theorem arm_last (r γ : Bool) :
    rel (cut V W X (Ion K)) (Sew.line K (R V y) (legAt K l r γ)
      (lastLine V (outer b l y))) = tensor 1 (arm K b l y r γ) := by
  rw [line_R]
  change tensor (trail K fun _ : V × X => false) (arm K b l y r γ) = _
  rw [blank]

theorem leg_pair (K : ℕ) (t : ℝ) :
    rel (cut V W X (Ion K)) (localHop K (echo x y t) (via a b l x y t)) =
      t • Join.joint K l l a b x y := by
  have d := in_place K (echo x y t) l (f:=firstLine W (outer a l x))
    (g:=lastLine V (outer b l y)) rfl
  change rel _ (t • (Transition.place (echo x y t) (Transition.core K (echo x y t).normal l) *
    trail K (Sew.mix (firstLine W (outer a l x)) (lastLine V (outer b l y))))) = _
  rw [← d]
  simp only [combine,echo,handX,handY,Bool.false_or,Bool.not_false,Bool.true_and,
    rel_scale,rel_sum,rel_mul,arm_first,arm_last,ten_mul,Matrix.one_mul,Matrix.mul_one,Join.joint]

end Replica
end HH
