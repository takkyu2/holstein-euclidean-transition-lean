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

theorem Thin.halo (a : Thin μ Y r) (G : Net V) (u : 0 ≤ r) (h : 7*(s+7) ≤ r) :
    Thin μ (fun i => G.halo (Y i)) s := by
  intro C
  let f := fun D i => D ⊆ Y i ∧ C ⊆ G.halo D
  have v (i) (e : C ⊆ G.halo (Y i)) : ∃ D ∈ (G.halo C).powerset, f D i := by
    refine ⟨G.halo C ∩ Y i,mem_powerset.mpr inter_subset_left,inter_subset_right,fun x t => ?_⟩
    obtain ⟨y,m,b⟩ := G.halo_mem.mp (e t)
    exact G.halo_mem.mpr ⟨y,mem_inter.mpr ⟨G.halo_mem.mpr ⟨x,t,G.sym b⟩,m⟩,b⟩
  have j (D : Finset V) (_e : D ∈ (G.halo C).powerset) :
      (∑ i with f D i, μ i) ≤ Rail.pos (-(s+7)*C.card) * ∑ i, μ i := by
    by_cases k : C ⊆ G.halo D
    · have g : (C.card:ℝ) ≤ 7*D.card := by exact_mod_cast (card_le_card k).trans (G.halo_size _)
      have z : Rail.pos (-r*D.card) ≤ Rail.pos (-(s+7)*C.card) := by
        apply Rail.pos_mono
        linarith only [mul_le_mul_of_nonneg_left g u,
          mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) C.card)]
      refine le_trans ?_ ((a D).trans (mul_le_mul_of_nonneg_right z bot_le))
      exact sum_le_sum_of_subset (fun _ t => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2.1⟩)
    simp [f,k]
  refine (cover μ (fun i => C ⊆ G.halo (Y i)) _ f v).trans ((sum_le_sum j).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  refine (mul_le_mul_of_nonneg_right (powers (G.halo C)) bot_le).trans ?_
  rw [← pos_add]
  apply Rail.pos_mono
  linarith only [show ((G.halo C).card:ℝ) ≤ 7*C.card by exact_mod_cast G.halo_size C]

end Canopy
end HH
