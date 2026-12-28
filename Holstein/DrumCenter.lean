module

public import Holstein.DrumRMS

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Drum

open scoped ENNReal ComplexConjugate
open Wave
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℂ} {a b c : ℝ}

theorem RMS.reduce [IsProbabilityMeasure μ] (p : RMS μ f a) :
    RMS μ (fun y => f y - ∫ z, f z ∂μ) a := by
  let z := ∫ y, f y ∂μ
  have i := (p.mem.integrable (by norm_num)).mul_const (conj z)
  have e (y) : ‖f y - z‖^2 = ‖f y‖^2 + ‖z‖^2 - 2*(f y * conj z).re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
  have j : Integrable (fun y => (f y * conj z).re) μ := i.re
  have u : ∫ y, (f y * conj z).re ∂μ = ‖z‖^2 := by
    refine (integral_re i).trans ?_
    rw [integral_mul_const]
    change (z * conj z).re = ‖z‖^2
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  refine ⟨p.nn,p.mem.sub (memLp_const _),?_⟩
  change ∫ y, ‖f y-z‖^2 ∂μ ≤ _
  simp_rw [e]
  erw [integral_sub (p.sq.add (integrable_const _)) (j.const_mul 2),
    integral_add p.sq (integrable_const _),integral_const_mul (2:ℝ),u]
  simp only [integral_const,probReal_univ,one_smul]
  linarith only [p.le,sq_nonneg ‖z‖]

theorem RMS.center [IsProbabilityMeasure μ] {z : ℂ} (p : RMS μ (fun y => f y-z) a) :
    RMS μ (fun y => f y - ∫ u, f u ∂μ) a := by
  have q : Integrable f μ := by
    have m := (p.mem.integrable (by norm_num)).add (integrable_const z)
    convert m using 1
    ext y
    simp
  have h := p.reduce
  simp only [integral_sub q (integrable_const z),integral_const,probReal_univ,one_smul,
    sub_sub_sub_cancel_right] at h
  exact h

theorem RMS.total {ι : Type} (s : Finset ι) {h : ι → X → ℂ} {k : ι → ℝ}
    (p : ∀ i ∈ s, RMS μ (h i) (k i)) : RMS μ (fun y => ∑ i ∈ s, h i y) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp;exact ⟨le_rfl,MemLp.zero,by simp⟩
  | @insert i s n ih =>
    simp only [sum_insert n]
    exact (p i (mem_insert_self ..)).add (ih fun j g => p j (mem_insert_of_mem g))

theorem RMS.mean_cost [IsProbabilityMeasure μ] {z : ℂ} (q : Integrable f μ)
    (p : RMS μ (fun y => f y-z) a) : ‖(∫ y, f y ∂μ)-z‖ ≤ a := by
  simpa only [integral_sub q (integrable_const z),integral_const,probReal_univ,one_smul]
    using p.mean

end Drum
end HH
