module

public import Holstein.WaveMotion
public import Holstein.WaveJoint
public import Holstein.WaveSkew

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

variable (p : Profile I k (k/16) P U) (g : space l ≤ I) (b : basis l)
include p g b

theorem Profile.stir_low (w d x v : E) :
    -k*‖d‖^2-P v ≤ chord (stir l k U) (duo x w) (duo v d) := by
  have h : 0 ≤ k := by linarith only [p.strong]
  refine transmit_at (p.motion g b 0 (w+d)) (p.motion g b 0 (w-d))
    (p.motion g b 0 w) (v:=v) ?_ x
  intro y z a
  rw [drift_diff]
  have j := p.lo (v+z) y
  rw [p.valid.same _ _ (g a)] at j
  linarith only [j,move_low k h (v+z) d]

theorem Profile.stir_high (w d x v : E) :
    chord (stir l k U) (duo x w) (duo v d) ≤ 3*k*(‖v‖^2+‖d‖^2) := by
  have h : 0 ≤ k := by linarith only [p.strong]
  have r (v w : E) := ((p.displace 0 w).rigid g).move v
  have t : reduce l (shift v (drift k 0 (w+d) U)) x +
      reduce l (shift (-v) (drift k 0 (w-d) U)) x -
      2*reduce l (drift k 0 w U) x ≤ 3*k*(‖v‖^2+‖d‖^2) := by
    refine transmit_upper ((r v (w+d)).law le_rfl b).1 ((r (-v) (w-d)).law le_rfl b).1
      (p.motion g b 0 w) (fun y => ?_) x
    rw [shift,shift,← sub_eq_add_neg,drift_diff]
    linarith only [p.hi v y,move_high k h v d]
  rw [shift_reduce,shift_reduce,shift,shift,← sub_eq_add_neg] at t
  exact t

theorem Profile.stir_both : Both (3*k) (firstCost P) (stir l k U) := by
  intro v x
  have u : 0 ≤ k := by linarith only [p.strong]
  have a := p.stir_low g b x.snd v.snd x.fst v.fst
  have t := p.stir_high g b x.snd v.snd x.fst v.fst
  rw [abs_le,WithLp.prod_norm_sq_eq_of_L2,firstCost]
  exact ⟨le_trans (by linarith only [mul_nonneg u (sq_nonneg ‖v.fst‖),mul_nonneg u (sq_nonneg ‖v.snd‖)]) a,t.trans (le_add_of_nonneg_right (p.valid.nn _))⟩

end Wave
end HH
