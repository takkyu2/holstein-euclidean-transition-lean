module

public import Holstein.SewBounded
public import Holstein.Wires

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay

variable {W X V : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] {K m : ℕ}


def basic (e : Edge X) : Transition.Link (Site X) :=
  ⟨left e,right e,lr e e,true,1⟩

omit [DecidableEq X] in
theorem basic_order (e : Edge X) : (standard X).front (right e) (left e) = true := rfl

omit [Fintype W] [DecidableEq W] in
theorem split_order (o : Layout W) {x y : W} (n : x ≠ y) :
    o.front x y = !o.front y x := by
  have d := o.opp x y n
  cases a : o.front x y <;> cases b : o.front y x <;> simp [sign,a,b] at d ⊢ <;> linarith

theorem canonical_skip (e : Edge X) (s : Basis X K) :
    stringOf (along (standard X) (basic e) (basic_order e)).tail s = string e s := by
  rw [← middle_string]
  refine prod_congr rfl fun i _ => ?_
  change (if mix ((standard X).front (left e))
    (skip (left e) ((standard X).front (right e))) i then sign (s i).1.1 else 1) = _
  by_cases n : i = left e
  · simp [n,mix,standard,skip]
  have h : before i (left e) = !before (left e) i := split_order (standard X) (Ne.symm n)
  simp only [mix,skip,n,↓reduceIte,standard,h,labels]
  cases i with | mk b j =>
    cases b
    · simp [before,left,right]
    simp [before,left,right]

theorem physical_hop (K : ℕ) (e : Edge X) :
    hopMode K (standard X) (left e) (right e) = JW e (hop K) := by
  have h := hop_along K (standard X) (basic e) rfl (basic_order e)
  have f : stringOf (K:=K) (along (standard X) (basic e) (basic_order e)).tail = string e :=
    funext (canonical_skip e)
  rw [localHop,f,show (basic e).normal = true by rfl,core_hop,
    show (basic e).scale = 1 by rfl,one_smul,one_smul] at h
  rw [JW,string_comm]
  exact h.symm

end Sew
end HH
