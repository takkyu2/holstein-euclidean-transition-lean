module

public import Holstein.WardBound

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Ward

open Word Matrix Product Heat Flow Macro Transport Gauge

open Period Z8
variable {d L : ℕ} [NeZero L] (h : 4 ≤ L) (b : d ≤ 3)
    {Q : (Roads d L → ℝ) → ℝ} (a : Form Q) (r : Invariant Q) {M : ℝ}
    (l : 0 ≤ M) (e : ∀ i j, |entry Q i j| ≤ M * exp (-(sep i.1 j.1:ℝ)/4))
    {F : Roads d L → ℝ} {u : ℝ} (p : Flat F u)


def amp (d : ℕ) (M : ℝ) := M * capacity * (d:ℝ)^2

include h b a r l e p
theorem norm_bound :
    |Q F| ≤ amp d M * (u+toll L) * (L:ℝ)^d := by
  rw [quadratic F a]
  refine (abs_sum_le_sum_abs ..).trans (le_trans
    (b:=∑ _ : Roads d L, M * (u+toll L) * (capacity*d)) (sum_le_sum fun i _ => ?_) ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (p.2.1 i)).trans
      (row_bound h b a r l e p i)
  simp only [sum_const,nsmul_eq_mul,card_univ,Roads,Sites,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,amp]
  exact le_of_eq (by ring)

end Ward
end HH
