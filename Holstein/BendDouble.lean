module

public import Holstein.BendPulse

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Bend

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew Join

variable {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W] [DecidableEq X] {K m : ℕ}
variable {E F G : Type} [Fintype E] [Fintype F] [Fintype G]
variable (S : Trial ρ₀) (a : Layout (Atom V S.m)) (b : Layout (Atom W S.m))
variable (g : E → V × V) (k : F → W × W)
variable (p : G → V) (r : G → W) (u : G → ℂ) (z : V → Sew.Tag) (w : W → Sew.Tag)


def repeatPort (p : G → V) : G × Bool → V := fun i => p i.1

theorem twice :
    Fold.seam (face S true a g (repeatPort p) z) (face S true a g (repeatPort p) z) =
      (2:ℂ) • Fold.seam (face S true a g p z) (face S true a g p z) := by
  rw [Fold.seam,Fold.seam,Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=G),
    Fintype.sum_prod_type (α₁:=G)]
  rw [Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,two_smul];rfl

theorem doubled (t : 0 < S.t) (h : ∀ i, ‖u i‖ ≤ 1/2) :
    Fold.pairTrace (Fold.padLeft (signal S u) (face S true a g p z))
      (Fold.padLeft (signal S u) (face S true a g p z)) =
      stitched S true true a a g g (repeatPort p) (repeatPort p) z (tint true z) := by
  have y (i) : ‖signal S u i‖^2 ≤ 2 := pulse_sq (h _) _
  have w := Join.reflect S a a g g (repeatPort p) (repeatPort p) true true z z t
  rw [Fold.pairTrace,Fold.join,twice] at w
  rw [Fold.pairTrace,Fold.join,Fold.pad_square _ _ y]
  exact w

end Bend
end HH
