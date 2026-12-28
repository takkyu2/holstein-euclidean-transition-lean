module

public import Holstein.SewJoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


def combine (K : ℕ) (e : Transition.Link W) (l : Bool) (f g : W → Bool) :=
  ∑ r, ∑ γ, line K e.x (legAt K (handX e.normal l) r γ) f *
    line K e.y (legAt K (handY e.normal l) r γ) g

theorem place_series {I E : Type} [DecidableEq I] (e : Transition.Link W) (s : Finset E)
    (F : E → Op (I × I)) :
    Transition.place e (∑ i ∈ s, F i) = ∑ i ∈ s, Transition.place e (F i) := by
  ext i j
  simp only [place_entry,Matrix.sum_apply]
  split <;> simp

theorem in_place (K : ℕ) (e : Transition.Link W) (l : Bool) {f g : W → Bool}
    (b : f e.y = false) :
    combine K e l f g =
      Transition.place e (core K e.normal l) * trail K (mix f g) := by
  simp only [combine,line_mul _ _ _ _ b,core,place_series,connect,tensor_link,Finset.sum_mul]

omit [Fintype W] [DecidableEq W] in
theorem earlier (o : Layout W) {x y : W} (n : x ≠ y) (h : o.front y x = true) :
    o.front x y = false := by
  have b := o.opp x y n
  cases e : o.front x y
  · rfl
  norm_num [h,e,sign] at b

def along (o : Layout W) (e : Transition.Link W) (h : o.front e.y e.x = true) : Route e where
  hand := false
  tail := mix (o.front e.x) (skip e.x (o.front e.y))
  dropX := by simp [mix,skip,o.self]
  dropY := by simp [mix,skip,earlier o e.sep h,o.self,e.sep.symm]

theorem step_pair (K : ℕ) (o : Layout W) {x y : W} (n : x ≠ y)
    (h : o.front y x = true) (γ : Bool) :
    (mode K o x γ)ᵀ * mode K o y γ =
      line K x (leg K true γ) (o.front x) *
      line K y (leg K false γ) (skip x (o.front y)) := by
  rw [mode,mode,line_T _ (o.self x),line_insert n _ _ (earlier o n h) h]
  rfl

end Sew
end HH
