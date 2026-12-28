module

public import Holstein.DeckPanel

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Deck

open scoped ENNReal
open Period Wave Glow Globe Grove Trunk Rail Flip Sea Cove
variable {d L b n m N : ℕ} [NeZero L] {x y z : Sites d L}
    {D G H J F : Glow.Field d L} {O P : Glow.Field d L → ℝ≥0∞}
    {U V : Glow.Field d L → ℝ} {k τ p t : ℝ} {u v : Loop.Chain d L ℤ}
    {i j : Roads d L} {A B I T : Finset (Roads d L)} {C M : Finset (Sites d L)}
variable {R : Glow.Field d L → ℝ} {r w : Sites d L → ℝ≥0∞} {c t₀ j₀ : ℝ≥0∞}

theorem angle_idle (t : reads x y F) (a : x ∉ C) (b : y ∉ C) :
    ∀ z ∈ C, idle (Wave.defect F) (pole z) := by
  intro z h D s
  have m : inner ℝ F (pole z) = 0 := by
    rw [pole,t,ite_eq_right (ne_of_mem_of_not_mem h a).symm,
      ite_eq_right (ne_of_mem_of_not_mem h b).symm,sub_zero]
  rw [Wave.defect,Wave.defect,inner_add_right,real_inner_smul_right,m,mul_zero,add_zero]

theorem angle_bound (c : Continuous R) (τ : ℝ) (A : Finset (Roads d L)) (F : Glow.Field d L) :
    total τ R A (Wave.defect F) 0 ≤ 2 * total τ R A 1 0 := by
  have y : Continuous (1 : Glow.Field d L → ℝ≥0∞) := continuous_const
  rw [total,total,← Cove.mean_mul _ (measurable c y _ _)]
  refine Cove.mono _ (fun x => ?_) _
  have t : Wave.defect F x ≤ 2 :=
    (ENNReal.ofReal_le_ofReal (show 1-cos (inner ℝ F x) ≤ 2 by
      linarith [neg_one_le_cos (inner ℝ F x)])).trans_eq (by norm_num)
  simp only [integrand,Melt.readings,Pi.one_apply,one_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right t bot_le

end Deck
end HH
