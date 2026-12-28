module

public import Holstein.DrumPlane
public import Holstein.WaveCompare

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

structure Ready (l : List E) (U : E → ℝ) : Prop where
  cont : Continuous U
  good : allowed l U
  red : Continuous (reduce l U)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def pdf (l : List E) (U : E → ℝ) (x y : E) := exp (reduce l U x - U y)

def law (l : List E) (U : E → ℝ) (x : E) : Measure E :=
  ((plane l).map (x+·)).withDensity fun y => ENNReal.ofReal (pdf l U x y)

def avg (l : List E) (U : E → ℝ) (f : E → F) (x : E) := ∫ y, f y ∂law l U x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pdf_pos (l : List E) (U : E → ℝ) (x y : E) : 0 < pdf l U x y := exp_pos _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ready.density (p : Ready l U) (x : E) : Continuous (pdf l U x) :=
  (continuous_const.sub p.cont).rexp

theorem Ready.mass (p : Ready l U) (h : Measurable P) (x : E) :
    ∫⁻ y, P y ∂law l U x = ENNReal.ofReal (exp (reduce l U x)) * test l U P x := by
  rw [law,lintegral_withDensity_eq_lintegral_mul _
    (p.density x).measurable.ennreal_ofReal h,lintegral_map
      ((p.density x).measurable.ennreal_ofReal.mul h) (by fun_prop)]
  rw [sheet l ((p.density x).measurable.ennreal_ofReal.mul h)]
  refine over_factor ENNReal.ofReal_ne_top fun z _ => ?_
  simp only [Pi.mul_apply,pdf,flux,sub_eq_add_neg,Real.exp_add,
    ENNReal.ofReal_mul (exp_pos _).le]
  ac_rfl

theorem Ready.prob (p : Ready l U) (x : E) : IsProbabilityMeasure (law l U x) := by
  constructor
  have q := p.mass (P:=1) measurable_const x
  rw [test_const,over_flux p.good,flux,← ENNReal.ofReal_mul (exp_pos _).le,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one] at q
  simpa using q

theorem Ready.move (p : Ready l U) (h : w ∈ space l) (x : E) :
    law l U (x+w) = law l U x := by
  ext s t
  have e := p.mass (P:=s.indicator 1) (measurable_const.indicator t) (x+w)
  rw [slides U h,test,across _ h] at e
  have q := e.trans (p.mass (P:=s.indicator 1) (measurable_const.indicator t) x).symm
  simpa [lintegral_indicator t] using q

theorem Ready.slip (p : Ready l U) (h : w ∈ space l) (f : E → F) (x : E) :
    avg l U f (x+w) = avg l U f x := by rw [avg,p.move h];rfl

theorem Ready.expand (p : Ready l U) {f : E → F} (h : Continuous f) (x : E) :
    avg l U f x = ∫ z, pdf l U x (x+z) • f (x+z) ∂plane l := by
  rw [avg,law,integral_withDensity_eq_integral_toReal_smul
    (p.density x).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (pdf_pos _ _ _ _).le]
  exact integral_map (by fun_prop) ((p.density x).smul h).aestronglyMeasurable

theorem Ready.pdf_int (p : Ready l U) (x : E) :
    Integrable (fun z => pdf l U x (x+z)) (plane l) ∧
    ∫ z, pdf l U x (x+z) ∂plane l = 1 := by
  have := p.prob x
  have e := p.expand (f:=fun _ => (1:ℝ)) continuous_const x
  simp [avg] at e
  refine ⟨?_,e.symm⟩
  by_contra q
  rw [integral_undef q] at e
  exact one_ne_zero e

end Drum
end HH
