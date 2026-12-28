module

public import Holstein.DoubleFit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Shard.Board

variable {ρ₀ : Option Bool}

open Word Matrix Phase Port Relay Sew Join Replica Gas

variable {V E : Type} [DecidableEq V] [DecidableEq E] (M : Board V E)
    (A B : Finset V) (S : Trial ρ₀) (z : V → Sew.Tag)


open Needle

omit [DecidableEq E] in
theorem pulse_field (q : E → ℂ) (h : ∀ i, ‖q i‖ ≤ 1/2) (i : ↥M.rim) :
    ‖M.portPhase (onEdge M.g A q) i‖ ≤ 1/2 := by
  simp only [portPhase,onEdge]
  split_ifs <;> first | exact h _ | rw [norm_neg];exact h _ | norm_num

theorem activated (q : E → ℂ) (t : 0 < S.t) (h : M.Agree true M.centers A B)
    (p : M.Outside q) (s : onEdge M.g A q = onEdge M.g B q) :
    Fold.pairTrace (M.armed A S z (M.portPhase (onEdge M.g A q)))
      (Fold.padRight (M.panel false B S z)) = stage M.g B M.Y S z q := by
  have j : M.Outside (onEdge M.g B q) := by
    intro i y
    simp [onEdge,p i y]
  rw [M.paired _ _ _ _ _ t h,s,stage,Bend.rename S (M.fullVertices B) M.fullEdges (r:=fun i => onEdge M.g B q i.1) (M.full_fit B _ j)]
  refine congrArg (Bend.entry S _ _) ?_
  funext i;cases i <;> rfl

end Shard.Board
end HH
