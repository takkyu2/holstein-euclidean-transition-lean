module

public import Holstein.TailBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

open Phase

def routes (k : ℕ) : ℝ := (2*(k:ℝ)+3*(2*k)^3)*156^(2*(k-1))

theorem route_bound {k : ℕ} (h : 1 ≤ k) :
    routes k * 18^k ≤ exp (3000*k) := by
  have n : (1:ℝ) ≤ k := by exact_mod_cast h
  have a : (k:ℝ) ≤ exp k := by linarith [add_one_le_exp (k:ℝ)]
  have b : (26:ℝ) ≤ exp (26*k) := by linarith [add_one_le_exp (26*(k:ℝ))]
  have c : (156:ℝ) ≤ exp 156 := by linarith [add_one_le_exp (156:ℝ)]
  have d : (18:ℝ) ≤ exp 18 := by linarith [add_one_le_exp (18:ℝ)]
  have g : 2*(k:ℝ)+3*(2*k)^3 ≤ exp (26*k)*(exp k)^3 := by
    refine le_trans ?_ (mul_le_mul b (pow_le_pow_left₀ (by positivity) a 3)
      (by positivity) (by positivity))
    have t := pow_le_pow_right₀ n (show 1 ≤ 3 by decide)
    rw [pow_one] at t
    linarith
  have p := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 156) c (2*(k-1))).trans
    (pow_le_pow_right₀ (show 1 ≤ exp 156 by linarith) (show 2*(k-1) ≤ 2*k by omega))
  refine (mul_le_mul (mul_le_mul g p (by positivity) (by positivity))
    (pow_le_pow_left₀ (by norm_num) d k) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith

theorem route_pay {k : ℕ} {κ : ℝ} (h : 1 ≤ k) (p : 12000 ≤ κ) :
    routes k * (18^k*exp (-(k:ℝ)*κ)) ≤ exp (-(κ/2)) * (1/2)^k := by
  have q : (1:ℝ) ≤ k := by exact_mod_cast h
  have b : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div,one_div_le_one_div (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1:ℝ)]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (route_bound h) (exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le b k)
      (exp_pos _).le))
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith

end Wall
end HH
