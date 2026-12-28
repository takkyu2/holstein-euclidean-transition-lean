module

public import Holstein.CanopyCover

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Canopy

open scoped ENNReal
open Gas Rail
open Period

variable {d L : ℕ} [NeZero L] {I : Type} [Fintype I] {μ : I → ℝ≥0∞}
    {Z : I → Finset (Sites d L × Sites d L)} {X : I → Finset (Sites d L)}
    {T : Finset (Sites d L)} {r s : ℝ}

omit [NeZero L] in
theorem Thin.project (a : Thin μ Z r) (t : T.card ≤ 3)
    (u : 0 ≤ r) (h : s+3 ≤ r)
    (p : ∀ i x, x ∈ X i → ∃ y ∈ T, (x,y) ∈ Z i) : Thin μ X s := by
  intro C
  let f := fun B i => B ⊆ Z i ∧ C.card ≤ B.card
  have v (i) (e : C ⊆ X i) : ∃ B ∈ (C ×ˢ T).powerset, f B i := by
    refine ⟨(C ×ˢ T) ∩ Z i,mem_powerset.mpr inter_subset_left,inter_subset_right,?_⟩
    suffices g : C ⊆ ((C ×ˢ T) ∩ Z i).image Prod.fst from (card_le_card g).trans card_image_le
    intro x j
    obtain ⟨y,k,b⟩ := p i x (e j)
    exact mem_image.mpr ⟨(x,y),mem_inter.mpr ⟨mem_product.mpr ⟨j,k⟩,b⟩,rfl⟩
  have j (B : Finset (Sites d L × Sites d L)) (_e : B ∈ (C ×ˢ T).powerset) :
      (∑ i with f B i, μ i) ≤ Rail.pos (-r*C.card) * ∑ i, μ i := by
    by_cases k : C.card ≤ B.card
    · have g : (C.card:ℝ) ≤ B.card := by exact_mod_cast k
      have z := Rail.pos_mono (mul_le_mul_of_nonpos_left g (neg_nonpos.mpr u))
      refine le_trans ?_ ((a B).trans (mul_le_mul_of_nonneg_right z bot_le))
      exact sum_le_sum_of_subset (fun _ t => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2.1⟩)
    simp [f,k]
  refine (cover μ (fun i => C ⊆ X i) _ f v).trans ((sum_le_sum j).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  refine (mul_le_mul_of_nonneg_right (powers (C ×ˢ T)) bot_le).trans ?_
  rw [← pos_add,card_product,Nat.cast_mul]
  apply Rail.pos_mono
  have z : (T.card:ℝ) ≤ 3 := by exact_mod_cast t
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) C.card),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) C.card)]

end Canopy
end HH
