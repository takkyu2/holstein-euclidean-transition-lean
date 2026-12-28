module

public import Holstein.JoinSwap

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W) (p : G → V) (q : G → W)


variable (l h : Bool) (z : V → Sew.Tag) (w : W → Sew.Tag)
    (c : Layout (Atom V S.m)) (d : Layout (Atom W S.m))

theorem twisted :
    twist (diagPair (Sew.factor a c) (Sew.factor b d)) (Join.core S l h a b g k p q) =
      Join.core S l h c d g k p q := by
  simp only [Join.core,twist_sub,apart_twist (fac_sq _ _) (fac_sq _ _),flip_body,twist_scalar,
    twist_sum,acrossCells,joint,twist_box,flip_arm]

omit [DecidableEq V] in
theorem pad_fixed {i j : Space S V} (p : Sew.pad S z i j ≠ 0) :
    Sew.factor a c i = Sew.factor a c j := by
  unfold Sew.factor
  rw [Sew.pad_even (R:=S) (z:=z) p]

theorem rearrange :
    stitched S l h a b g k p q z w = stitched S l h c d g k p q z w := by
  symm
  rw [stitched,← twisted S a b,stitched,stat,stat]
  refine heat_equiv (diag_sq (fac_sq a c) (fac_sq b d)) ?_ _ _
  intro i j u
  rw [box_at] at u
  rw [diagPair,diagPair,pad_fixed _ _ _ _ (left_ne_zero_of_mul u),
    pad_fixed _ _ _ _ (right_ne_zero_of_mul u)]

end Join
end HH
