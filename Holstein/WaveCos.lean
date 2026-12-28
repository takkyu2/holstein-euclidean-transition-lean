module

public import Holstein.WaveWeight

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

theorem defect_sq (x : ℝ) : 1-cos x ≤ x^2/2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (show |sin (x/2)| ≤ |x/2| from abs_sin_le_abs) 2
  rw [sq_abs,sq_abs] at h
  have j := cos_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at j
  linarith only [j,h,sin_sq_add_cos_sq (x/2)]

theorem exp_square (x : ℝ) : x^2/4 ≤ exp x + exp (-x) - 2 := by
  have t : |x/2| ≤ |exp (x/2)-exp (-(x/2))| := by
    rcases le_total 0 (x/2) with h|h
    · rw [abs_of_nonneg h]
      exact le_trans (by linarith only [add_one_le_exp (x/2),
        exp_le_one_iff.mpr (neg_nonpos.mpr h)]) (le_abs_self _)
    rw [abs_of_nonpos h]
    exact le_trans (by linarith only [add_one_le_exp (-(x/2)),exp_le_one_iff.mpr h])
      (neg_le_abs _)
  have v := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,sq_abs,sub_sq,mul_assoc 2] at v
  simp only [sq,← exp_add,add_neg_cancel,exp_zero,add_halves,← neg_add] at v
  linarith only [v]

theorem defect_exp (x : ℝ) :
    (1-cos x)+4 ≤ 2*(exp x + exp (-x)) := by
  linarith only [defect_sq x,exp_square x]

end Wave
end HH
