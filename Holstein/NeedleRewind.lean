module

public import Holstein.BendRewind
public import Holstein.NeedleToken

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Needle

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard

variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (q : E → ℂ) {N : ℕ} (x : V → Tri.Spin N) (w : ℝ)


theorem stage_rev :
    stage g A Y S (tone S (Tri.rewind ∘ x) w) (-q) = stage g A Y S (tone S x w) q := by
  have h : (fun i : ↥Y => onEdge g A (-q) i.1) = -(fun i => onEdge g A q i.val) := by
    funext i
    simp only [onEdge,Pi.neg_apply];split <;> simp
  rw [stage,stage,h]
  exact Bend.rewind S (edge g A Y) _ (fun v => x (owner g v.1)) w

theorem tax_rev (i : E) :
    tax g A S (tone S (Tri.rewind ∘ x) w) i = tax g A S (tone S x w) i := by
  have f : dyad g S (tone S (Tri.rewind ∘ x) w) i = dyad g S (tone S x w) i :=
    Bend.bare S (edge g ∅ {i}) (fun v => x (owner g v.1)) w
  simp only [tax,f,Shard.toll,Function.comp_apply,Bend.road]

theorem share_rev [Fintype E] :
    share g A S (tone S (Tri.rewind ∘ x) w) (-q) = share g A S (tone S x w) q := by
  simp only [share,priced,stage_rev,tax_rev]

end Needle
end HH
