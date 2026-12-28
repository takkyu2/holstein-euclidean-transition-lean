module

public import Holstein.SewCombine

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


theorem step_reverse (K : ℕ) (o : Layout W) {x y : W} (n : x ≠ y)
    (h : o.front y x = true) (γ : Bool) :
    (mode K o y γ)ᵀ * mode K o x γ =
      line K x (leg K true γ)ᵀ (o.front x) *
      line K y (leg K false γ)ᵀ (skip x (o.front y)) := by
  have a := congrArg Matrix.transpose (step_pair K o n h γ)
  have v : skip x (o.front y) y = false := by simp [skip,o.self]
  rw [transpose_mul,transpose_transpose,transpose_mul,line_T _ v,line_T _ (o.self x),
    line_comm n.symm _ _ (by simp [skip]) (earlier o n h)] at a
  exact a

theorem hop_along (K : ℕ) (o : Layout W) (e : Transition.Link W) (d : e.normal = true)
    (h : o.front e.y e.x = true) :
    localHop K e (along o e h) = e.scale • hopMode K o e.x e.y := by
  have z := in_place K e false (g:=skip e.x (o.front e.y)) (earlier o e.sep h)
  change e.scale • (Transition.place e (core K e.normal false) *
    trail K (mix (o.front e.x) (skip e.x (o.front e.y)))) = _
  rw [← z,combine,hopMode,Fintype.sum_bool,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun γ _ => ?_
  rw [step_pair K o e.sep h,step_reverse K o e.sep h,d,add_comm]
  rfl

theorem hop_swap (K : ℕ) (o : Layout W) (x y : W) :
    hopMode K o x y = hopMode K o y x := by
  refine sum_congr rfl fun _ _ => add_comm _ _

end Sew
end HH
