module

public import Holstein.DrumLaw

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

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Cap (h : E → F) (r : ℝ) : Prop where
  cont : Continuous h
  le : ∀ x, ‖h x‖ ≤ r

omit [MeasurableSpace E] [BorelSpace E] in
theorem prepare (e : Elastic U k R) (q : 0 ≤ R) (h : allowed l U) : Ready l U := by
  refine ⟨e.cont,h,?_⟩
  have t := (e.fill_of q h).cont
  have eq : reduce l U = fun x => fill l k U x - k/2 * ‖(space l).starProjection x‖^2 :=
    funext fun x => by simp [fill]
  rw [eq];exact t.sub (by fun_prop)

omit [MeasurableSpace E] [BorelSpace E] in
theorem ready (p : Profile I k m f U) (e : Elastic U k R) (q : 0 ≤ R)
    (d : space l ≤ I) (b : basis l) : Ready l U :=
  prepare e q ((p.rigid d).law le_rfl b).1

theorem support (l : List E) : ∀ᵐ z ∂plane l, z ∈ space l := by
  let S : Set E := (space l : Set E)ᶜ
  have m : MeasurableSet S := (space l).isClosed_of_finiteDimensional.measurableSet.compl
  rw [ae_iff]
  change plane l S = 0
  have t := origin l (P:=S.indicator 1) (measurable_const.indicator m)
  have h : over l (S.indicator (1 : E → ℝ≥0∞)) 0 = over l
      (fun _ => (0:ℝ≥0∞)*1) (0:E) :=
    over_orbit fun z p => by
      rw [Set.indicator_of_notMem (by simpa [S] using p),zero_mul]
  rw [h,over_scale _ _ ENNReal.zero_ne_top] at t
  simpa [lintegral_indicator m] using t

theorem Ready.local_eq (p : Ready l U) {h i : E → F} (a : Continuous h) (b : Continuous i)
    (eq : ∀ z ∈ space l, h (x+z) = i (x+z)) : avg l U h x = avg l U i x := by
  rw [p.expand a,p.expand b]
  exact integral_congr_ae ((support l).mono fun z t => by simp only [eq z t])

variable {h : E → F}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F] in
theorem Cap.nn (a : Cap h r) : 0 ≤ r := (norm_nonneg _).trans (a.le 0)

omit [NormedSpace ℝ F] in
theorem Cap.int (a : Cap h r) (p : Ready l U) (x) : Integrable h (law l U x) := by
  have := p.prob x
  exact Integrable.of_bound a.cont.aestronglyMeasurable _ (Eventually.of_forall a.le)

theorem Cap.norm (a : Cap h r) (p : Ready l U) (x) : ‖avg l U h x‖ ≤ r := by
  have := p.prob x
  simpa [avg] using norm_integral_le_of_norm_le_const
    (μ:=law l U x) (f:=h) (Eventually.of_forall a.le)

theorem Cap.weigh (a : Cap h r) (p : Ready l U) (x) :
    Integrable (fun z => pdf l U x (x+z) • h (x+z)) (plane l) := by
  have b := p.density x
  have d := a.cont
  refine ((p.pdf_int x).1.mul_const r).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [norm_smul,Real.norm_of_nonneg (pdf_pos ..).le]
  exact mul_le_mul_of_nonneg_left (a.le _) (pdf_pos ..).le

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F] in
theorem Cap.sq (a : Cap h r) : Cap (fun x => ‖h x‖^2) (r^2) := by
  refine ⟨a.cont.norm.pow _,fun x => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (a.le x) 2

end Drum
end HH
