module

public import Holstein.ArcPin

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem core_int (τ x : ℝ) : IntegrableOn (fibre τ x) inside :=
  (fibre_cont τ x).integrableOn_Icc

theorem core_pos (τ x : ℝ) : 0 < core τ x := by
  rw [core,integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun z => (fibre_pos τ x z).le) (core_int _ _)]
  have w : Function.support (fibre τ x) = Set.univ :=
    Set.eq_univ_of_forall fun z => (fibre_pos τ x z).ne'
  rw [w,Measure.restrict_apply_univ,inside,Real.volume_Icc,ENNReal.ofReal_pos]
  linarith only [radius_pos]

theorem to_centre (ht : 0 < τ) (x : ℝ) :
    Tendsto (fun n : ℕ => free (pit τ x n)) atTop (𝓝 (centre τ x)) := by
  have p : Tendsto (fun n : ℕ => mass (boltz (pit τ x n))) atTop (𝓝 (core τ x)) := by
    rw [core,← integral_indicator (show MeasurableSet inside from measurableSet_Icc)]
    refine tendsto_integral_of_dominated_convergence (boltz (pit τ x 0))
      (fun n => (Density.int (pit_valid ht x n)).aestronglyMeasurable)
      (Density.int (pit_valid ht x 0)) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall (pin ht x))
    rw [Real.norm_eq_abs,abs_of_pos (Density.pos (pit_valid ht x n) y),split_pit]
    refine mul_le_of_le_one_right (Density.pos (pit_valid ht x 0) y).le (exp_le_one_iff.mpr ?_)
    unfold wall;exact neg_nonpos.mpr (by positivity)
  exact (p.log (core_pos τ x).ne').neg

theorem centre_bounds (ht : 0 < τ) (x v : ℝ) :
    63/64*strength τ*v^2 ≤ centre τ (x+v)+centre τ (x-v)-2*centre τ x ∧
    centre τ (x+v)+centre τ (x-v)-2*centre τ x ≤ strength τ*v^2 := by
  have j := ((to_centre ht (x+v)).add (to_centre ht (x-v))).sub ((to_centre ht x).const_mul 2)
  exact ⟨ge_of_tendsto j (Eventually.of_forall (pit_below ht x v)),
    le_of_tendsto j (Eventually.of_forall (pit_above ht x v))⟩

end Arc
end HH
