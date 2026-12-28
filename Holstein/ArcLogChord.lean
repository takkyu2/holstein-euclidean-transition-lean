module

public import Holstein.ArcLog

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem log_chord (hp : 0 < k) (ha : k ≤ a) (hb : k ≤ b) (hc : k ≤ s)
    (h : |b-a| ≤ u) (j : |s-a| ≤ u) (t : |b+s-2*a| ≤ z) :
    |log b + log s - 2*log a| ≤ z/k + 2*(u^2/k^2) := by
  have p := hp.trans_le ha
  have v : |(b-a)/a+(s-a)/a| ≤ z/k := by
    rw [← add_div,abs_div,abs_of_pos p,show b-a+(s-a) = b+s-2*a by ring]
    exact (div_le_div_of_nonneg_right t p.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans t) hp ha)
  rw [abs_le] at v ⊢
  constructor
  · linarith only [v.1,log_tail hp ha hb h,log_tail hp ha hc j]
  · linarith only [v.2,log_tangent p (hp.trans_le hb),log_tangent p (hp.trans_le hc),
      show 0 ≤ u^2/k^2 by positivity]

end Arc
end HH
