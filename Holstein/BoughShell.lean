module

public import Holstein.BoughRaw
public import Holstein.BoughStar

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Bough

open scoped Matrix.Norms.Operator ComplexConjugate
open Word Matrix Phase Port Bundle Relay Sew Join Replica Gas Shard
variable {ρ₀ : Option Bool}
variable {V E : Type} [DecidableEq V] [DecidableEq E] (g : E → V × V)
    (A : Finset V) (Y : Finset E)
variable (S : Trial ρ₀) (z : V → Sew.Tag) (q : E → ℂ) {U W : Finset E}
variable [Fintype E] {B : Finset V} (x : E → ℝ)

def pose (p : V → ℝ) (z : V → Sew.Tag) := Sprig.adjust (Sprig.trim ∘ p) z

def stay (g : E → V × V) (x : E → ℝ) (p : V → ℝ) (i : E) :=
  ((x i - (p (g i).1 - p (g i).2) : ℝ) : ℂ)

variable (p : V → ℝ)

omit [Fintype E] in
theorem reposition :
    draw g A Y S z (fun i => (x i:ℂ)) = draw g A Y S (pose p z) (stay g x p) := by
  rw [rotate g A Y S z (stay g x p) p (fun i => (x i:ℂ)) (by intros;simp [stay])]
  exact wrap ..

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem shell (d : Within (radius S.D) z) (a : ∀ i, (z i).angle = 0) :
    Within (radius S.D) (pose p z) := by
  refine ⟨d.tilt,fun i => ?_⟩
  simp only [pose,Sprig.adjust,Marks.rotate,a,zero_add,Function.comp_apply]
  refine (Sprig.trim_le _).trans ?_
  have g := S.D.positive
  have t : 0 < Period.slope S.D := S.D.slope
  have h : 0 ≤ (Wall.Model.rangeField (32*S.D.c)+1) / Period.slope S.D := by
    unfold Wall.Model.rangeField;positivity
  rw [radius]
  linarith only [h,pi_pos]

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem pay (a : ∀ i, (z i).angle = 0) (i : E) (e : p (g i).1 - p (g i).2 = x i) :
    toll g S.D z (fun j => (x j:ℂ)) i = (exp (-Shard.basic g S.D (pose p z) i):ℝ) := by
  have h : Shard.basic g S.D (pose p z) i =
      ordinary S.D (z (g i).1).color (z (g i).2).color (x i) := by
    rw [Shard.basic,Replica.fee]
    simp only [pose,Sprig.adjust,Marks.rotate,a,zero_add,Function.comp_apply]
    rw [show Sprig.trim (p (g i).1) - Sprig.trim (p (g i).2) =
        x i + (Sprig.turns (p (g i).2)-Sprig.turns (p (g i).1)) • (2*π) by
          rw [← e,sub_smul,Sprig.trim,Sprig.trim];ring]
    exact periodic ..
  rw [h,toll,price_real,Complex.ofReal_exp,Complex.ofReal_neg]

end Bough
end HH
