module

public import Holstein.SpreadGrow

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Spread

open Period Z8 Loop
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {n m s : ℕ} {A B : ℝ} {f g h : Sites d L → ℝ} {F G : Glow.Field d L}

theorem toll_two (p : 0 < m) : (m:ℝ)*toll 2 m = 1 := by
  rw [toll,Real.sqrt_inv,Real.sqrt_sq (Nat.cast_nonneg _),mul_inv_cancel₀ (by positivity)]

theorem toll_three (n : ℕ) : (↑(2^n:ℕ):ℝ)*toll 3 (2^n) ≤ (3/4:ℝ)^n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [toll,mul_pow,Real.sq_sqrt (by positivity),Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_right_comm _ n 2,pow_right_comm _ n 3,← inv_pow,← mul_pow,pow_right_comm (3/4:ℝ)]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem fee_two (n : ℕ) : fee 2 n = 2*(n:ℝ) := by
  unfold fee
  have e (j : ℕ) := toll_two (m:=2^j) (by positivity)
  simp only [e];simp [mul_comm]

theorem fee_three (n : ℕ) : fee 3 n ≤ 12 := by
  have k (i : ℕ) := mul_le_mul_of_nonneg_left (toll_three i) (by norm_num : (0:ℝ) ≤ 3)
  unfold fee
  rw [Nat.cast_ofNat]
  refine (sum_le_sum (s:=range n) fun i _ => k i).trans ?_
  rw [← mul_sum,geom_sum_eq (by norm_num : (3/4:ℝ) ≠ 1)]
  rw [show (3:ℝ)/4-1 = -(1/4) by norm_num, div_neg,div_div_eq_mul_div]
  linarith only [show 0 ≤ (3/4:ℝ)^n by positivity]

end Spread
end HH
