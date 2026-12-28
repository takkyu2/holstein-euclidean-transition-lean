module

public import Holstein.DrumBound
public import Holstein.CrestCompact

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Sea Melt
variable {L b : ℕ} [NeZero L] {x y z : Sites 2 L} {G F : Glow.Field 2 L}
    {R : Glow.Field 2 L → ℝ} {k τ : ℝ} {A B I T : Finset (Roads 2 L)}
    {C M X Y : Finset (Sites 2 L)}

theorem Bound.mean {a : Glow.Field 2 L → Glow.Field 2 L → ℝ≥0∞}
    {z : Glow.Field 2 L → ℝ≥0∞} {w : Glow.Field 2 L → Sites 2 L → ℝ≥0∞}
    (p : ∀ G, bounded G → Bound (a G) (z G) (w G))
    (ma : ∀ i j, Measurable (fun G => a G (pitch 0 i j)))
    (mz : Measurable z) (mw : ∀ x, Measurable (fun G => w G x)) :
    Bound (fun F => Sea.average (fun G => a G F)) (Sea.average z)
      (fun x => Sea.average (fun G => w G x)) := by
  intro x y
  have e : Measurable (fun G => allowance2 (sep x y)*z G) := measurable_const.mul mz
  have f : Measurable (fun G => charge (sep x y)*w G x) := measurable_const.mul (mw x)
  rw [← Crest.join (f:=fun t G => a G (pitch 0 (x+t) (y+t))) univ (fun _ => ma _ _)]
  refine (average_mono (fun G g => p G g x y)).trans_eq ?_
  have i : Measurable (fun G => allowance2 (sep x y)*z G + charge (sep x y)*w G x) := e.add f
  rw [Crest.scale i,Crest.add e f,Crest.scale mz,Crest.scale (mw x)]

variable (f : Crest.Frame b τ R M I) (h : cold (Arc.strength τ))
include f h

theorem slice (e : bounded G) (T : Finset (Roads 2 L)) :
    Bound (fun F => sliceAt τ R (optionAt I T ∅) (Wave.defect F) 0 G)
      (sliceAt τ R (optionAt I T ∅) 1 0 G) (Crest.returns b τ R M I T G) := by
  have s := f.smooth.scene f.rule f.low f.high f.side f.all T e
  exact (lifted_bound s h).scale (marks τ (optionAt I T ∅) G)

theorem pool (G : Glow.Field 2 L) (e : bounded G) :
    Bound (fun F => Crest.bundle τ R I ∅ (Wave.defect F) 0 G)
      (Crest.bundle τ R I ∅ 1 0 G) (Crest.surcharge b τ R M I G) :=
  (Bound.join (s₁:=Iᶜ.powerset) (fun T _ => slice f h e T)).grow
    (Crest.returns_le f.rule e R M I)

theorem compact :
    Bound (fun F => thermal τ R I (Wave.defect F) 0) (thermal τ R I 1 0)
      (fun x => Crest.bill b M x * thermal τ R I 1 0) := by
  have m (x y : Sites 2 L) :
      Measurable (Crest.bundle τ R I ∅ (Wave.defect (pitch 0 x y)) 0) :=
    Finset.measurable_sum _ fun T _ => slice_meas f.rule.pos f.smooth.cyclic f.smooth.cont
      (Wave.defect_cont _) (Rail.periodic_angle (pitch_zero x y)) (optionAt I T ∅) 0
  have r := (Bound.mean (pool f h) m (f.meas ∅ 0) f.debt).grow f.amount
  have e := f.charge (show Continuous (1 : Glow.Field 2 L → ℝ≥0∞) from continuous_const)
    (Rail.periodic_one _ _) 0
  apply Bound.cancel (constant_pos f.rule.pos f.rule.cool.pos I).ne' (constant_finite τ I)
  intro x y
  have j (z : Sites 2 L) := f.charge (Wave.defect_cont _)
    (Rail.periodic_angle (pitch_zero (x+z) (y+z))) 0
  simpa only [e,j,mul_left_comm (Crest.bill b M x) (Melt.constant τ I)] using r x y

end Drum
end HH
