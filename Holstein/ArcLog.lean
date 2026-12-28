module

public import Holstein.ArcEnvelope

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem log_tangent (ha : 0 < a) (hb : 0 < b) :
    log b - log a ≤ (b-a)/a := by
  rw [← Real.log_div hb.ne' ha.ne',sub_div,div_self ha.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem log_distance (hp : 0 < k) (ha : k ≤ a) (hb : k ≤ b) :
    |log b-log a| ≤ |b-a|/k := by
  have H {p q : ℝ} (u : k ≤ p) (v : k ≤ q) : log q-log p ≤ |q-p|/k := by
    refine (log_tangent (hp.trans_le u) (hp.trans_le v)).trans ?_
    exact (div_le_div_of_nonneg_right (le_abs_self _) (hp.trans_le u).le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hp u)
  exact abs_le.mpr ⟨by rw [neg_le,neg_sub,abs_sub_comm];exact H hb ha,H ha hb⟩

theorem log_tail (hp : 0 < k) (ha : k ≤ a) (hb : k ≤ b) (h : |b-a| ≤ u) :
    (b-a)/a - u^2/k^2 ≤ log b - log a := by
  have p := hp.trans_le ha
  have q := hp.trans_le hb
  have w : (b-a)^2/(a*b) ≤ u^2/k^2 := by
    rw [← sq_abs (b-a)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2)
      (mul_pos p q).le).trans (div_le_div_of_nonneg_left (sq_nonneg _)
        (pow_pos hp 2) (by rw [sq];gcongr))
  have j : (b-a)/a - (b-a)^2/(a*b) = -((a-b)/b) := by field_simp;ring
  linarith only [w,j,log_tangent q p]

end Arc
end HH
