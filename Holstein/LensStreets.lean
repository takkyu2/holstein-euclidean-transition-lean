module

public import Holstein.LensNumbers

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Lens

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew Period Marks
variable {ρ₀ : Option Bool} {m n N K : ℕ}
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (R : Trial ρ₀) (g : E → V × V) (o : Layout (Atom V R.m))

def onSites (V : Type) (σ : Equiv.Perm (Site (Fin m))) : Equiv.Perm (Atom V m) :=
  Equiv.prodCongr (Equiv.refl V) σ

variable (σ : Equiv.Perm (Fin R.m))

theorem home_same (v : V) :
    rel (change (onSites V (renumber σ))) (home R o v) =
      home R (o.pull (onSites V (renumber σ)).toEmbedding) v := by
  rw [home,home,rel_sum]
  symm
  refine Fintype.sum_equiv (Equiv.prodCongr σ σ) _ _ fun e => ?_
  exact (change_hop (onSites V (renumber σ)) o (v,left e) (v,right e)).symm

theorem bridge_same (v w : V) :
    rel (change (onSites V (renumber σ))) (Sew.bridge R o v w) =
      Sew.bridge R (o.pull (onSites V (renumber σ)).toEmbedding) v w := by
  simp only [Sew.bridge,rel_sum]
  symm
  refine sum_congr rfl fun b _ => Fintype.sum_equiv σ _ _ fun j => ?_
  exact (change_hop (onSites V (renumber σ)) o (v,b,j) (w,!b,j)).symm

def Preserves (σ : Equiv.Perm (Site (Fin R.m))) :=
  ∀ l : Layout (Atom V R.m),
    rel (change (onSites V σ)) (body R g l) =
      body R g (l.pull (onSites V σ).toEmbedding)

theorem unaltered : Preserves R g (renumber σ) := by
  intro l
  simp only [body,Sew.flow,rel_minus,rel_scale,rel_diagonal,cost_name,bias_name,
    rel_plus,rel_sum,home_same,bridge_same]

theorem reverse_groups (S : Trial ρ₀) (h : ρ₀ = none ∨ ρ₀ = some true) :
    Preserves S g (swapGroups (Fin S.m)) := by
  rcases h with rfl|rfl
  · exact Marks.body_flip S g
  exact Sheet.body_switch S g

end Lens
end HH
