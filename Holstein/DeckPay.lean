module

public import Holstein.DeckMass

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

omit [NeZero L] in
theorem amount_nn (τ : ℝ) (B : Finset (Roads d L)) (D : Glow.Field d L) :
    0 ≤ amount τ B D := mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

omit [NeZero L] in
theorem amount_bound (h : Probe (Arc.strength τ) D) (B : Finset (Roads d L)) :
    amount τ B D ≤ 1 := by
  have v : τ^2 ≤ Arc.strength τ :=
    le_mul_of_one_le_right (sq_nonneg _) (by norm_num [Arc.α])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right v (sq_nonneg ‖D‖)).trans h.1)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [NeZero L] in
theorem pair_bond (g : amount τ B D ≤ 1) (F : Glow.Field d L) :
    2 * bond τ B F ≤ (1+ENNReal.ofReal (amount τ B D)) *
      (bond τ B (F+D) + bond τ B (F + -D)) := by
  apply pair_exp (amount_nn ..) g
  unfold score amount
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [PiLp.add_apply,PiLp.add_apply,PiLp.neg_apply,← sub_eq_add_neg]
  linarith only [mul_le_mul_of_nonneg_left (pair_cost (F i) (D i)) (sq_nonneg τ)]

end Deck
end HH
