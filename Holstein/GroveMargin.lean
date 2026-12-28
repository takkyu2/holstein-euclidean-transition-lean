module

public import Holstein.GroveScale

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Grove

open scoped ENNReal
open Period Z8 Wave Glow Globe
variable {d L r R N : ℕ} {x y z : Sites d L} {i j : Fin d}
    {A B C D : Finset (Roads d L)} {S T : Finset (Finset (Roads d L))}
    {U V : Glow.Field d L → ℝ} {F G H : Glow.Field d L}
    {I : Submodule ℝ (Glow.Field d L)} {P : Glow.Field d L → ℝ}
    {l o : List (Sites d L)} {k m δ s t : ℝ}
variable [NeZero L] {M M' : Finset (Sites d L)}
variable {u v w : ℝ} {C₀ : Finset (Roads d L)}

section
omit [NeZero L]

theorem loss_pos (h : 1024 ≤ k) (n : ℕ) : 0 < loss k n := by
  rw [loss];linarith only [h,slack_small n]

theorem loss_small (h : 1024 ≤ k) (n : ℕ) : 16*(loss k n+slack n) ≤ k := by
  rw [loss];linarith only [h,slack_pos n]

theorem loss_ok (h : 1024 ≤ k) (n : ℕ) : loss k n + slack n < k := by
  linarith only [h,loss_small h n]

theorem fits (h : 0 < N) (a : 0 ≤ t) (u : t ≤ unit N) :
    2*(12*t/2^count N)^2 ≤ slack N := by
  have r : (2:ℝ)^count N = unit N ^ 6 := by rw [unit,← pow_mul,count,mul_comm N]
  have b : 2 ≤ unit N := by
    simpa only [unit,pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1 ≤ N from h)
  have m : (288:ℝ) ≤ unit N^9 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) b 9)
  rw [slack,r]
  have := unit_pos N
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u
      (by norm_num : (0:ℝ) ≤ 12)) (show 0 ≤ unit N ^ 6 by positivity)) 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith only [m]

end

theorem cost_ok (p : 0 ≤ u) (h : A ⊆ box z (outer N)) :
    (u+unit N)*A.card+unit N ≤ cost d u N :=
  add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((card_le_card h).trans (Loop.box_card _ _))) (add_nonneg p (unit_pos N).le)) _

end Grove
end HH
