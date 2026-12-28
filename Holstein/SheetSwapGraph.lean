module

public import Holstein.SheetSwap

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sheet

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Marks

variable {N : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (R : Trial (some true)) (g : E → V × V) (x : V → Tri.Spin N) (u : ℂ)
    (o : Layout (Atom V R.m))

omit [DecidableEq V] in
theorem flip_tensor (j₀ : ∀ i, (x i).1 ≠ .sc) :
    rel (change (Marks.exchange V R.m)) (Sew.pad R (styleU R.D u ∘ (Tri.flip N ∘ x))) =
      Sew.pad R (styleU R.D u ∘ x) := by
  ext i j
  rw [rel_at,each,each]
  exact prod_congr rfl fun v _ => flip_full R (x v).1 (j₀ v) (Tri.arg (x v).2)
    (u/slope R.D) (Period.split R V i v) (Period.split R V j v)

theorem home_switch (v : V) :
    rel (change (Marks.exchange V R.m)) (home R o v) =
      home R (o.pull (Marks.exchange V R.m).toEmbedding) v := by
  rw [home,home,rel_sum]
  symm
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun e => ?_
  rw [hop_swap]
  exact (change_hop (Marks.exchange V R.m) o (v,right e) (v,left e)).symm

theorem bridge_switch (v w : V) :
    rel (change (Marks.exchange V R.m)) (Sew.bridge R o v w) =
      Sew.bridge R (o.pull (Marks.exchange V R.m).toEmbedding) v w := by
  simp only [Sew.bridge,rel_sum]
  let b : Equiv.Perm Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
  symm
  refine Fintype.sum_equiv b _ _ fun p => sum_congr rfl fun j _ => ?_
  exact (change_hop (Marks.exchange V R.m) o (v,p,j) (w,!p,j)).symm

theorem body_switch :
    rel (change (Marks.exchange V R.m)) (body R g o) =
      body R g (o.pull (Marks.exchange V R.m).toEmbedding) := by
  simp only [body,Sew.flow,rel_minus,rel_scale,rel_diagonal,cost_name,bias_name,
    rel_plus,rel_sum,home_switch,bridge_switch]


theorem swapped (j₀ : ∀ i, (x i).1 ≠ .sc) :
    Marks.graph R g (Tri.flip N ∘ x) u = Marks.graph R g x u := by
  rw [Marks.graph,Marks.graph,Sew.read,rel_heat (change (Marks.exchange V R.m)),
    flip_tensor R x u j₀,rel_scale]
  change trace (_ * NormedSpace.exp ((-R.time) •
    complexify (rel (change (Marks.exchange V R.m)) (body R g (seq _))))) = _
  rw [body_switch,← Sew.reading]

end Sheet
end HH
