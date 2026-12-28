module

public import Holstein.RingDistance

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

variable {d m L K R : ℕ} [NeZero m] [NeZero L] {β t μ u : ℝ}


def rise (R : ℕ) (r : ℕ) := log ((min r R:ℕ) + (1:ℝ))

theorem upper_log (a b : ℕ) (h : a ≤ b+1) :
    log ((a:ℝ)+1) - log ((b:ℝ)+1) ≤ 1/((b:ℝ)+1) := by
  have i : (a:ℝ) ≤ b+1 := by exact_mod_cast h
  rw [← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

theorem change_rise (R a b : ℕ) (h : a ≤ b+1) (k : b ≤ a+1) :
    |rise R a - rise R b| ≤ if a ≤ R then 2/((a:ℝ)+1) else 0 := by
  unfold rise
  by_cases e : a ≤ R
  · rw [ite_eq_left e,min_eq_left e]
    have t := upper_log (min b R) a (by omega)
    have p := upper_log a (min b R) (by omega)
    have c : (a:ℝ)+1 ≤ 2*((min b R:ℕ)+ (1:ℝ)) := by
      exact_mod_cast (by omega : a+1 ≤ 2*(min b R+1))
    have u : 1/((min b R:ℕ)+(1:ℝ)) ≤ 2/((a:ℝ)+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact abs_le.mpr ⟨by linarith only [t,div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ a+1)],p.trans u⟩
  rw [ite_eq_right e,min_eq_right (by omega : R ≤ a),min_eq_right (by omega : R ≤ b)]
  simp

theorem gradual (R a b : ℕ) (h : a ≤ b+1) (k : b ≤ a+1) (v : 0 ≤ u) (w : u ≤ 1/2) :
    |u*rise R a - u*rise R b| ≤ 1 := by
  rw [← mul_sub,abs_mul,abs_of_nonneg v]
  refine (mul_le_mul_of_nonneg_left (change_rise R a b h k) v).trans ?_
  split
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  simp

end Z8
end HH
