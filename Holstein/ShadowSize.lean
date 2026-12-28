module

public import Holstein.ShadowMargin

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {d L : ℕ} [NeZero L] {S : Type}
variable (M : Model (Z8.Box d L) S) {i j : Z8.Box d L} {B E : Finset (Z8.Box d L × Z8.Box d L)}
open Web
variable {t r : Z8.Box d L} {z : Z8.Box d L → ℝ}

theorem footprint_size (b : d ≤ 3)
    (u : i ∈ M.footprint t E) : (M.footprint t E).card ≤ (2*E.card)^3 := by
  have q := (M.in_shade u).1
  rw [footprint,ite_eq_left q]
  split
  · have h := card_pos.mpr q.1
    refine (rearRay_size t E).trans ?_
    rw [← sq]
    exact (Nat.pow_le_pow_left (by omega : E.card ≤ 2*E.card) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  · next h =>
      rw [card_univ,show Fintype.card (Z8.Box d L) = L^d by simp [Z8.Box]]
      exact (Nat.pow_le_pow_right (NeZero.pos L) b).trans (Nat.pow_le_pow_left (by omega) _)

theorem affordable {n : ℕ} {s q : ℝ} (m : 1 ≤ n) (a : s ≤ (2*(n:ℝ))^3)
    (u : q ≤ 5*n) : (7:ℝ)*s * exp (2+q) ≤ exp (100*n) := by
  have l : (1:ℝ) ≤ n := by exact_mod_cast m
  have v : 2*(n:ℝ) ≤ exp (2*n) := by linarith [add_one_le_exp (2*(n:ℝ))]
  have k := mul_le_mul_of_nonneg_left (a.trans
    (pow_le_pow_left₀ (by positivity) v 3)) (by norm_num : (0:ℝ) ≤ 7)
  refine (mul_le_mul_of_nonneg_right (k.trans
    (mul_le_mul_of_nonneg_right (show (7:ℝ) ≤ exp 7 by linarith [add_one_le_exp (7:ℝ)])
      (by positivity))) (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,exp_le_exp]
  push_cast
  linarith

end Wall.Model
end HH
