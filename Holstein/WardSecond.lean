module

public import Holstein.WardPolar

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge
open Period Z8
variable {d L : ℕ} [NeZero L] {Q : (Roads d L → ℝ) → ℝ}
    {P : Fin d → ℝ} {f : Sites d L → ℝ} {u M : ℝ}

variable (b : d ≤ 3) (l : 0 ≤ M) (e : ∀ i j, |entry Q i j| ≤ M * exp (-(sep i.1 j.1:ℝ)/4))
  (s : ∀ a, |P a| ≤ 1) (p : Profile f u)

include b l e s p
theorem polar_error (i : Roads d L) :
    |∑ j, P j.2 * ((f j.1 - f i.1)^2/2) * entry Q i j| ≤
      M * (4*u^2) * (capacity*d) := by
  refine le_trans (abs_sum_le_sum_abs ..) (le_trans
    (b:=∑ j : Roads d L, M * (4*u^2) * radiusCost (sep i.1 j.1)) ?_ ?_)
  · refine sum_le_sum fun j _ => ?_
    rw [mul_assoc,abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (s _)) ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (f j.1 - f i.1)^2/2),mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (e i j) (by positivity)) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (moment_two p _ _) l
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm capacity]
  exact mul_le_mul_of_nonneg_left (sum_kernel i.1 b) (Nat.cast_nonneg _)

theorem polar_bound (h : 4 ≤ L) (a : Form Q) (r : Invariant Q) :
    |Q (polar P f)| ≤ amp d M * (4*u^2+toll L) * (L:ℝ)^d := by
  have z : Flat (fun j : Roads d L => P j.2) 0 :=
    ⟨le_rfl,fun j => s j.2,fun x y a => by simp⟩
  rw [polar_formula a]
  refine (abs_sum_le_sum_abs ..).trans (le_trans
    (b:=∑ _ : Roads d L, M * (4*u^2+toll L) * (capacity*d)) (sum_le_sum fun i _ => ?_) ?_)
  · rw [abs_mul]
    have j : |f i.1 ^ 2 * (∑ j, P j.2 * entry Q i j)| ≤ M * (0+toll L) * (capacity*d) := by
      rw [abs_mul,abs_pow]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (p.2.1 i.1))).trans
        (row_bound h b a r l e z i)
    refine (mul_le_of_le_one_left (abs_nonneg _) (s i.2)).trans
      ((abs_sub ..).trans ((add_le_add j (polar_error b l e s p i)).trans (le_of_eq ?_)))
    ring
  simp only [sum_const,nsmul_eq_mul,card_univ,Roads,Sites,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,amp]
  exact le_of_eq (by ring)

end Ward
end HH
