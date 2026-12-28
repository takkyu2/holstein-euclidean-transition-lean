module

public import Holstein.CanopyCover

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Canopy

open scoped ENNReal
open Gas Rail
variable {V I W : Type} [DecidableEq V] [Fintype I]
    {μ : I → ℝ≥0∞} {Y Z : I → Finset V}
    {A B C D : Finset V} {r s t : ℝ}
open scoped Classical

theorem Thin.union (a : Thin μ Y r) (b : Thin μ Z r)
    (u : 0 ≤ r) (h : 2*(s+1) ≤ r) : Thin μ (fun i => Y i ∪ Z i) s := by
  intro C
  let f := fun D i => D ⊆ Y i ∧ C \ D ⊆ Z i
  have v (i) (e : C ⊆ Y i ∪ Z i) : ∃ D ∈ C.powerset, f D i := by
    refine ⟨C ∩ Y i,mem_powerset.mpr inter_subset_left,inter_subset_right,fun x t => ?_⟩
    obtain ⟨k,j⟩ := mem_sdiff.mp t
    exact (mem_union.mp (e k)).resolve_left fun m => j (mem_inter.mpr ⟨k,m⟩)
  have j (D : Finset V) (e : D ∈ C.powerset) :
      (∑ i with f D i, μ i) ≤ Rail.pos (-(s+1)*C.card) * ∑ i, μ i := by
    have q (A : Finset V) (t : C.card ≤ 2*A.card) :
        Rail.pos (-r*A.card) ≤ Rail.pos (-(s+1)*C.card) := by
      have g : (C.card:ℝ) ≤ 2*A.card := by exact_mod_cast t
      apply Rail.pos_mono
      linarith only [mul_le_mul_of_nonneg_left g u,mul_le_mul_of_nonneg_right h
        (Nat.cast_nonneg (α:=ℝ) C.card)]
    by_cases t : C.card ≤ 2*D.card
    · refine le_trans ?_ ((a D).trans (mul_le_mul_of_nonneg_right (q D t) bot_le))
      exact sum_le_sum_of_subset (fun _ k => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2.1⟩)
    have d : C.card ≤ 2*(C \ D).card := by rw [card_sdiff_of_subset (mem_powerset.mp e)];omega
    refine le_trans ?_ ((b (C \ D)).trans (mul_le_mul_of_nonneg_right (q _ d) bot_le))
    exact sum_le_sum_of_subset (fun _ k => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp k).2.2⟩)
  refine (cover μ (fun i => C ⊆ Y i ∪ Z i) _ f v).trans ((sum_le_sum j).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  refine (mul_le_mul_of_nonneg_right (powers C) bot_le).trans_eq ?_
  rw [← pos_add];congr 1;ring

end Canopy
end HH
