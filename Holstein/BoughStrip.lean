module

public import Holstein.BendDouble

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


theorem strip_sq {z : ℂ} (h : |z.im| ≤ 1/2) (r : Bool) : ‖pulse z r‖^2 ≤ 2 := by
  have p : (-Complex.I * (sign r:ℂ) * z / 2).re ≤ 1/4 := by
    rcases abs_le.mp h with ⟨x,y⟩
    cases r <;> simp [sign] <;> linarith
  rw [pulse,Complex.norm_exp,sq,← Real.exp_add]
  exact (exp_le_exp.mpr (show _ ≤ (1:ℝ)/2 by linarith only [p])).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

theorem strip_double (t : 0 < S.t) (h : ∀ i, |(u i).im| ≤ 1/2) :
    Fold.pairTrace (Fold.padLeft (signal S u) (face S true a g p z))
      (Fold.padLeft (signal S u) (face S true a g p z)) =
      stitched S true true a a g g (repeatPort p) (repeatPort p) z (tint true z) := by
  have y (i) : ‖signal S u i‖^2 ≤ 2 := strip_sq (h _) _
  have w := Join.reflect S a a g g (repeatPort p) (repeatPort p) true true z z t
  rw [Fold.pairTrace,Fold.join,twice] at w
  rw [Fold.pairTrace,Fold.join,Fold.pad_square _ _ y]
  exact w

end Bend
end HH
