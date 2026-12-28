module

public import Holstein.SeamEvent

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

theorem cover_number {k : ℕ} (h : 1 ≤ k) :
    (k:ℝ)*9*1404^(2*(k-1)) ≤ exp (3000*k) := by
  have q : (1:ℝ) ≤ k := by exact_mod_cast h
  have a : (k:ℝ) ≤ exp k := by linarith [add_one_le_exp (k:ℝ)]
  have b : (9:ℝ) ≤ exp (9*k) := by linarith [add_one_le_exp (9*(k:ℝ))]
  have d : (1404:ℝ) ≤ exp 1404 := by linarith [add_one_le_exp (1404:ℝ)]
  have e := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1404) d (2*(k-1))).trans
    (pow_le_pow_right₀ (show 1 ≤ exp 1404 by linarith) (show 2*(k-1) ≤ 2*k by omega))
  refine (mul_le_mul (mul_le_mul a b (by norm_num) (exp_pos _).le) e
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

theorem pay_walk {k : ℕ} {κ : ℝ} (h : 1 ≤ k) (p : 12000 ≤ κ) :
    (k:ℝ)*9*1404^(2*(k-1))*exp (-(k:ℝ)*κ) ≤ exp (-(κ/2)) * (1/2)^k := by
  have q : (1:ℝ) ≤ k := by exact_mod_cast h
  have b : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div,one_div_le_one_div (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1:ℝ)]
  refine (mul_le_mul_of_nonneg_right (cover_number h) (exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le b k)
      (exp_pos _).le))
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem half_sum (n : ℕ) : ∑ k ∈ Icc 1 n, ((1:ℝ)/2)^k ≤ 1 := by
  have e (l : ℕ) : (∑ k ∈ Icc 1 l, ((1:ℝ)/2)^k) + (1/2)^l = 1 := by
    induction l with
    | zero => simp
    | succ l ih =>
      have v : Icc 1 (l+1) = insert (l+1) (Icc 1 l) := by ext;simp;omega
      rw [v,sum_insert (by simp),pow_succ]
      linarith
  linarith only [e n,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

end Wall
end HH
