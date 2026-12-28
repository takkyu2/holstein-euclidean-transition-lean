module

public import Holstein.Uniform
public import Holstein.Threshold

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat

variable {d m : ℕ} [NeZero m] {c h t β : ℝ}

theorem anisotropy : Δ * J < 1 := by
  have e : Δ * J = (1-exp (-2))/2 := by
    rw [Δ,J,← mul_div_assoc,← mul_assoc,← exp_add]
    norm_num
  rw [e]
  linarith [exp_pos (-2)]

theorem J_lt : J < 1 :=
  lt_of_le_of_lt (le_mul_of_one_le_left J_pos.le Δ_gt.le) anisotropy

theorem budget_field (m d : ℕ) (h : ℝ) (hh : |h| ≤ Δ) :
    |m * J * h| ≤ m + 2*(d:ℝ) := by
  rw [abs_mul,abs_mul,abs_of_pos J_pos,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
  have u : J * |h| ≤ 1 :=
    (mul_le_mul_of_nonneg_left hh J_pos.le).trans (by rw [mul_comm]; exact anisotropy.le)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) u).trans
    (le_add_of_nonneg_right (by positivity))

theorem transfer_scale (m : ℕ) [NeZero m] (ht : 0 < t) (c : ℝ) :
    beta c m t * t^2 = c / (m * J) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have := J_pos
  unfold beta scale
  field_simp

theorem regime (d m : ℕ) [NeZero m] (ht : 0 < t) (hc : 1 ≤ c)
    (hs : 2052*(m+2*(d:ℝ))*t^2 ≤ 1) :
    4 ≤ beta c m t ∧ 1 ≤ beta c m t * t^2 * (m+2*(d:ℝ)) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have r : 1 ≤ beta c m t * t^2 * (m+2*(d:ℝ)) := by
    rw [transfer_scale m ht,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hp J_pos),one_mul]
    have u := mul_le_of_le_one_right hp.le J_lt.le
    exact u.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hc))
  refine ⟨?_,r⟩
  have u : 0 ≤ beta c m t :=
    div_nonneg (zero_le_one.trans hc) (scale_pos m ht).le
  linarith only [r,mul_le_mul_of_nonneg_left hs u]

theorem protocol_bound (d m : ℕ) [NeZero m] (ht : 0 < t) (hc : 1 ≤ c)
    (hs : 2052*(m+2*(d:ℝ))*t^2 ≤ 1) (hh : |h| ≤ Δ) (n : ℕ) :
    let b := c/(m*J)
    let C := Flow.traceRate (m + 2*(d:ℝ))
    let V := vol (Index d m (n+3))
    |beta c m t * press d m t (beta c m t) (field m t h) n -
       Flow.logZ (Flow.spin (wire d m (n+3)) (m*J*h)) b / V| ≤
      b*C*t/2 + 4*exp (-beta c m t/4) := by
  obtain ⟨hb,hg⟩ := regime d m ht hc hs
  have q := uniform_projection (budget d m (by omega : 3 ≤ n+3)) (budget_field m d h hh)
    ht hb hg hs
  have e : t^2 * (m * J * h) = field m t h := by unfold field scale;ring
  rw [e,transfer_scale m ht,← free_exp (budget d m (by omega : 3 ≤ n+3))
    (by linarith : 1 ≤ beta c m t),Real.log_exp] at q
  have r := vol_pos (Index d m (n+3))
  dsimp only
  apply le_of_mul_le_mul_right _ r
  conv_lhs => rhs; rw [← abs_of_pos r]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ r.ne']
  unfold press
  rw [mul_right_comm (beta c m t)]
  exact q.trans_eq (by rw [← transfer_scale m ht]; unfold vol;ring)

end Z8
end HH
