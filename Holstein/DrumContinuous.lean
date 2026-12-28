module

public import Holstein.DrumCap

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {l j o : List E} {x y u v w : E} {a b c r s t k m R : ℝ}
    {U V W f g : E → ℝ} {P Q : E → ℝ≥0∞} {I J H : Submodule ℝ E}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F}

theorem Cap.smooth (a : Cap h r) (p : Ready l U) : Continuous (avg l U h) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let d (y z : E) := pdf l U y (y+z)
  let q (y z : E) := min (d y z) (d x z)
  have dp (y z : E) : 0 ≤ d y z := (pdf_pos ..).le
  have qp (y z : E) : 0 ≤ q y z := le_min (dp ..) (dp ..)
  have dc (y) : Continuous (d y) := (p.density y).comp (continuous_const.add continuous_id)
  have dh (z) : Continuous (fun y => d y z) :=
    (p.red.sub (p.cont.comp (continuous_id.add continuous_const))).rexp
  have qc (y) : Continuous (q y) := (dc y).min (dc x)
  have qh (z) : Continuous (fun y => q y z) := (dh z).min continuous_const
  have b (y z) : ‖q y z‖ ≤ d x z := by rw [Real.norm_of_nonneg (qp ..)];exact min_le_right ..
  have qi (y) : Integrable (q y) (plane l) :=
    (p.pdf_int x).1.mono' (qc y).aestronglyMeasurable (Eventually.of_forall (b y))
  have cq : Continuous (fun y => ∫ z, q y z ∂plane l) :=
    continuous_of_dominated (fun y => (qc y).aestronglyMeasurable)
      (fun y => Eventually.of_forall (b y)) (p.pdf_int x).1 (Eventually.of_forall qh)
  let g (y z : E) := q y z • h (y+z)
  have gc (y) : Continuous (g y) := (qc y).smul (a.cont.comp (continuous_const.add continuous_id))
  have gb (y z) : ‖g y z‖ ≤ d x z*r := by
    unfold g;rw [norm_smul]
    exact mul_le_mul (b y z) (a.le _) (norm_nonneg _) (dp ..)
  have gi (y) : Integrable (g y) (plane l) :=
    ((p.pdf_int x).1.mul_const r).mono' (gc y).aestronglyMeasurable (Eventually.of_forall (gb y))
  have cg : Continuous (fun y => ∫ z, g y z ∂plane l) :=
    continuous_of_dominated (fun y => (gc y).aestronglyMeasurable)
      (fun y => Eventually.of_forall (gb y)) ((p.pdf_int x).1.mul_const r)
      (Eventually.of_forall fun z => (qh z).smul (a.cont.comp (continuous_id.add continuous_const)))
  have t : Tendsto (fun y => avg l U h y - ∫ z, g y z ∂plane l) (𝓝 x) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have ts := (tendsto_const_nhds (x:=(1:ℝ)) (f:=𝓝 x) |>.sub (cq.tendsto x)).mul_const r
    have e : q x = d x := funext fun z => min_self _
    rw [e,show ∫ z, d x z ∂plane l = 1 from (p.pdf_int x).2,sub_self,zero_mul] at ts
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) ts
    rw [p.expand a.cont,← integral_sub (a.weigh p y) (gi y)]
    have i (z : E) : 0 ≤ d y z - q y z := sub_nonneg.mpr (min_le_left ..)
    have e0 : 1 = ∫ z, d y z ∂plane l := (p.pdf_int y).2.symm
    rw [e0,← integral_sub (p.pdf_int y).1 (qi y),← integral_mul_const]
    refine norm_integral_le_of_norm_le (((p.pdf_int y).1.sub (qi y)).mul_const r)
      (Eventually.of_forall fun z => ?_)
    change ‖d y z • h (y+z) - q y z • h (y+z)‖ ≤ _
    rw [← sub_smul,norm_smul,Real.norm_of_nonneg (i z)]
    exact mul_le_mul_of_nonneg_left (a.le _) (i z)
  have w := t.add (cg.tendsto x)
  simp only [sub_add_cancel,zero_add] at w
  unfold ContinuousAt
  rw [show avg l U h x = ∫ z, g x z ∂plane l by
    rw [p.expand a.cont];simp only [g,q,min_self,d]]
  exact w

theorem Cap.after (a : Cap h r) (p : Ready l U) : Cap (avg l U h) r :=
  ⟨a.smooth p,a.norm p⟩

end Drum
end HH
