module

public import Holstein.OscLadder

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}

def strength (b : Bool) (i : Ion K) := ∑ j, (side b K j i)^2

theorem strength_bound (b : Bool) (i : Ion K) :
    strength b i ≤ atom i + (if b then 1 else 0) := by
  by_cases h : ∃ j, side b K j i ≠ 0
  · obtain ⟨j,g⟩ := h
    rw [strength,sum_eq_single j]
    · exact scalar b g
    · exact fun l _ v => by rw [show side b K l i = 0 from not_not.mp fun t => v (column b t g)];norm_num
    · simp
  push Not at h
  simpa [strength,h] using add_nonneg (atom_nonneg i)
    (show (0:ℝ) ≤ if b then 1 else 0 by split <;> simp)

theorem side_product (b : Bool) (k : ℕ) :
    (side b k)ᵀ * side b k = diagonal (strength (K:=k) b) := by
  ext i j
  rw [Matrix.mul_apply,diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [strength,sq]
  rw [ite_eq_right h]
  refine sum_eq_zero fun l _ => ?_
  rw [transpose_apply]
  exact not_not.mp fun u => h (row b (left_ne_zero_of_mul u) (right_ne_zero_of_mul u))

theorem site_mass (b : Bool) (x : Site X) (v : Vec (Basis X K)) :
    mass (loc x (side b K) *ᵥ v) ≤ ∑ s, v s ^ 2 * (atom (s x) + (if b then 1 else 0)) := by
  have u : mass (loc x (side b K) *ᵥ v) =
      ev v ((loc x (side b K))ᵀ * loc x (side b K)) := by
    rw [mass_dot,ev_mul,transpose_transpose]
  rw [u,loc_T,← loc_mul,side_product,loc_diag,ev_diag]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (strength_bound b _) (sq_nonneg _)

end Osc
end HH
