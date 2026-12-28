module

public import Holstein.FlipResponse
public import Holstein.ArcWrap

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Sea

open scoped ENNReal
open Period Z8 Wave Glow Globe Grove Trunk Rail Flip
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → ℝ≥0∞} {x v : E} {l : List E}
variable [MeasurableSpace E] [BorelSpace E]

theorem roll (f : ℝ → ℝ≥0∞) (m : Measurable f) :
    ∫⁻ y, f y = ∫⁻ y in Arc.band, ∑' n : ℤ, f (y+Arc.step n) := by
  have a (n : ℤ) : (∫⁻ y in Arc.band, f (y+Arc.step n)) = ∫⁻ y in Arc.strip n, f y := by
    rw [← lintegral_indicator (s:=Arc.strip n) measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Arc.strip n).indicator f) (Arc.step n),
      ← lintegral_indicator (s:=Arc.band) measurableSet_Ioc]
    refine lintegral_congr fun y => ?_
    simp [Set.indicator,Arc.strip,Arc.band]
  have g : Pairwise (Function.onFun Disjoint Arc.strip) := fun _ _ t =>
    (lt_or_gt_of_ne t).elim Arc.strip_stop fun h => (Arc.strip_stop h).symm
  rw [lintegral_tsum (f:=fun n y => f (y+Arc.step n)) (fun n => (m.comp
    (show Continuous fun y : ℝ => y+Arc.step n by fun_prop).measurable).aemeasurable)]
  simp_rw [a]
  rw [← lintegral_iUnion (s:=Arc.strip) (fun _ => measurableSet_Ioc) g,Arc.strip_univ,setLIntegral_univ]

def circle : List E → (E → ℝ≥0∞) → E → ℝ≥0∞
  | [], A => A
  | v::l, A => fun x => ∫⁻ t in Arc.band, circle l A (x+t • v)

omit [MeasurableSpace E] [BorelSpace E] in
theorem circle_mono (l : List E) (e : ∀ x, A x ≤ B x) (x : E) :
    circle l A x ≤ circle l B x := by
  induction l generalizing x with
  | nil => exact e x
  | cons v l ih => exact lintegral_mono (fun _ => ih _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem circle_shift (l : List E) (A : E → ℝ≥0∞) (v x : E) :
    circle l A (x+v) = circle l (fun y => A (y+v)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons w l ih =>
    rw [circle,circle]
    exact lintegral_congr fun t => by rw [add_right_comm x v,ih]

theorem circle_meas (l : List E) (m : Measurable A) : Measurable (circle l A) := by
  induction l with
  | nil => exact m
  | cons v l ih =>
    rw [circle]
    exact (ih.comp (show Continuous (fun p : E × ℝ => p.1+p.2 • v) by fun_prop).measurable
      ).lintegral_prod_right' (ν:=volume.restrict Arc.band)

end Sea
end HH
