module

public import Holstein.MarksExchange
public import Holstein.MarksDial

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Marks

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period

variable {m K N : ℕ} {W V E : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype E]


def exchange (V : Type) (m : ℕ) : Equiv.Perm (Atom V m) :=
  Equiv.prodCongr (Equiv.refl V) (swapGroups (Fin m))

variable (R : Run) (g : E → V × V) (x : V → Tri.Spin N) (u : ℂ)
    (o : Layout (Atom V R.m))

omit [DecidableEq V] in
theorem pad_flip :
    rel (change (exchange V R.m)) (Sew.pad R (styleU R.D u ∘ (Tri.flip N ∘ x))) =
      Sew.pad R (styleU R.D u ∘ x) := by
  ext i j
  rw [rel_at,each,each]
  exact prod_congr rfl fun v _ => swap_full R (x v).1 (Tri.arg (x v).2)
    (u/slope R.D) (Period.split R V i v) (Period.split R V j v)

theorem home_flip (v : V) :
    rel (change (exchange V R.m)) (home R o v) =
      home R (o.pull (exchange V R.m).toEmbedding) v := by
  rw [home,home,rel_sum]
  symm
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun e => ?_
  rw [hop_swap]
  exact (change_hop (exchange V R.m) o (v,right e) (v,left e)).symm

theorem bridge_flip (v w : V) :
    rel (change (exchange V R.m)) (Sew.bridge R o v w) =
      Sew.bridge R (o.pull (exchange V R.m).toEmbedding) v w := by
  simp only [Sew.bridge,rel_sum]
  let b : Equiv.Perm Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
  symm
  refine Fintype.sum_equiv b _ _ fun p => sum_congr rfl fun j _ => ?_
  exact (change_hop (exchange V R.m) o (v,p,j) (w,!p,j)).symm

theorem body_flip :
    rel (change (exchange V R.m)) (body R g o) =
      body R g (o.pull (exchange V R.m).toEmbedding) := by
  simp only [body,Sew.flow,rel_minus,rel_scale,rel_diagonal,cost_name,bias_name,
    rel_plus,rel_sum,home_flip,bridge_flip]

end Marks
end HH
