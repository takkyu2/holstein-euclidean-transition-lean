module

public import Holstein.DrumPropagate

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flip_over (l : List E) (P : E → ℝ≥0∞) (x) :
    over l (fun y => P (-y)) x = over l P (-x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    simp only [over,ih,neg_add,← neg_smul]
    exact lintegral_neg_eq_self (fun t : ℝ => over l P (-x + t • v))

theorem flip_plane (l : List E) : (plane l).map (fun y => -y) = plane l := by
  ext s t
  have e : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator t
  have i : ∫⁻ z, s.indicator 1 z ∂(plane l).map (fun y => -y) =
      ∫⁻ z, s.indicator 1 z ∂plane l := by
    rw [lintegral_map e (by fun_prop),origin (P:=fun z => s.indicator 1 (-z)) l (e.comp measurable_neg),origin l e]
    simpa only [neg_zero] using flip_over l (s.indicator 1) 0
  simpa [lintegral_indicator t] using i

theorem plane_inv (l : List E) {h : E → ℂ} (c : Continuous h) :
    ∫ z, h z ∂plane l = ∫ z, h (-z) ∂plane l := by
  conv_lhs => rw [← flip_plane l]
  exact integral_map (by fun_prop) c.aestronglyMeasurable

def Mirror (h : E → ℂ) := ∀ y, h (-y) = conj (h y)

variable {h i : E → ℂ}

theorem avg_flip (p : Ready l U) (q : Ready l V) (a : Twin U V) (c : Continuous h)
    (d : Continuous i) (s : ∀ y, h (-y) = conj (i y)) (x) :
    avg l U h (-x) = conj (avg l V i x) := by
  rw [p.expand c,q.expand d,← integral_conj,plane_inv l]
  · apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [← neg_add,pdf,a.reduce_of l x,a (x+y),s (x+y),Complex.real_smul,
      map_mul,Complex.conj_ofReal]
  have z := p.density (-x)
  exact ((z.smul c).comp (continuous_const.add continuous_id))

theorem Mirror.after (d : Mirror h) (c : Continuous h) (p : Ready l U) (a : Twin U U) :
    Mirror (avg l U h) := avg_flip p p a c c d

theorem Mirror.real (d : Mirror h) (c : Continuous h) (p : Ready l U) (a : Twin U U) :
    ((avg l U h 0).re:ℂ) = avg l U h 0 :=
  Complex.conj_eq_iff_re.mp (by rw [← d.after c p a 0,neg_zero])

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem mirror_signal (v : E) : Mirror (signal v) :=
  fun y => by rw [signal,inner_neg_right,spin_neg];rfl

omit [InnerProductSpace ℝ E] in
theorem Mirror.mul (p : Mirror h) (q : Mirror i) : Mirror (fun y => h y * i y) :=
  fun y => by simp only [p y,q y,map_mul]

end

end Drum
end HH
