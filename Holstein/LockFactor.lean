module

public import Holstein.LockTwist

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lock

open Word Matrix Phase Port Bundle Transition Relay Sew Join

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (l : Bool) (a : Bits I) (c : Bits J)


def entangled (l : Bool) (a : Bits I) (c : Bits J) (A X : Op I) (B Y : Op J) (t : ℝ) :=
  apart A B - t •
    (tensor X (if l then diagonal c.total else 1) +
      tensor (if l then 1 else diagonal a.total) Y)

variable {F : COp I} {G : COp J} {A X : Op I} {B Y : Op J}

omit [Fintype I] [Fintype J] in
theorem untie (p : Homog a false A) (q : Homog c false B)
    (x : Homog a true X) (y : Homog c true Y) (t : ℝ) :
    entangled l a c A X B Y t = twist (phase l a c) (apart (A-t • X) (B-t • Y)) := by
  have h : apart (A-t • X) (B-t • Y) =
      apart A B - t • (tensor X (1:Op J) + tensor (1:Op I) Y) := by
    simp only [apart,smul_add,sub_left,sub_right,scale_left,scale_right]
    abel
  rw [h,twist_sub,stationary l a c p q,twist_scalar,twist_add,
    change_L l a c x,change_R l a c y,entangled]

theorem remove (p : Homog a false A) (q : Homog c false B)
    (x : Homog a true X) (y : Homog c true Y)
    (f : Homog a false F) (g : Homog c false G) (β t : ℝ) :
    stat β (box F G) (entangled l a c A X B Y t) =
      stat β F (A-t • X) * stat β G (B-t • Y) := by
  rw [untie l a c p q x y,← stat_pair,stat,stat]
  exact heat_equiv (square l a c) (fun i j u =>
    frozen l a c f g (i:=i) (j:=j) (left_ne_zero_of_mul u) (right_ne_zero_of_mul u)) _ _

end Lock
end HH
