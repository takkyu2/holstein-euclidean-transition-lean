module

public import Holstein.Pinning

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


variable {c k : ℝ} {A B : Cell.Spin} {h : ℕ → ℝ} {g : Point → ℝ}

theorem abs_test (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (c k h f ε C : ℝ) (hc : 0 ≤ C)
    (b : ∀ x y, Cell.Valid x → Cell.Valid y → |g (x,y)| ≤
      ε + C * (Cell.freeCell Δ c k x y - f)) :
    |observe X c h g| ≤ ε + C * gibbs (X:=X) c h (defect c k f) := by
  have u (i : Double X) : |g (point i)| ≤ ε + C * (free c k i - f) :=
    b _ _ (in_disk _) (in_disk _)
  rw [observe,onGrid,defect_avg]
  calc
    _ ≤ ∑ i : Double X, |sample c h i * g (point i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i : Double X, sample c h i * (ε + C * (free c k i - f)) := by
      exact sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (sample_nn ..)]
        exact mul_le_mul_of_nonneg_left (u i) (sample_nn ..)
    _ = ε + C * (onGrid (X:=X) c h (free c k) - f) := by
      simp only [onGrid,mul_add,sum_add_distrib,← Finset.sum_mul,sample_sum,one_mul]
      simp_rw [mul_left_comm (sample c h _) C,← Finset.mul_sum]
      simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,sample_sum,one_mul]
    _ ≤ _ := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (le_add_of_nonneg_left (gibbs_ge slack_nn)) _) hc) _

theorem pinned_zero (hc : 0 < c) (t : Tendsto h atTop (𝓝 k))
    (u : Continuous g) (w : ∀ a b, Cell.Minimizes Δ c k a b → g (a,b) = 0) :
    Tendsto (fun n => observe (Fin n) c (h n) g) atTop (𝓝 0) := by
  obtain ⟨A,B,m⟩ := Cell.exists_minimum Δ c k
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨C,b,d⟩ := separate m u w (half_pos e)
  have j := (limit_cost hc m t).const_mul C
  rw [mul_zero] at j
  filter_upwards [eventually_gt_atTop 0,j.eventually (gt_mem_nhds (half_pos e))] with n hn s
  let : NeZero n := ⟨hn.ne'⟩
  rw [Real.dist_eq,sub_zero]
  exact (abs_test (Fin n) c k (h n) _ _ C b d).trans_lt
    (by simpa only [add_halves] using add_lt_add_right s (ε/2))

theorem observe_sub (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) (g j : Point → ℝ) :
    observe X c h (fun a => g a - j a) = observe X c h g - observe X c h j := by
  simp only [observe,onGrid,mul_sub,sum_sub_distrib]

theorem observe_const (X : Type) [Fintype X] [DecidableEq X] (c h r : ℝ) :
    observe X c h (fun _ => r) = r := by
  simp only [observe,onGrid,← Finset.sum_mul,sample_sum,one_mul]

theorem pin (hc : 0 < c) (t : Tendsto h atTop (𝓝 k))
    (u : Continuous g) {r : ℝ} (w : ∀ a b, Cell.Minimizes Δ c k a b → g (a,b) = r) :
    Tendsto (fun n => observe (Fin n) c (h n) g) atTop (𝓝 r) := by
  have q := (pinned_zero (g:=fun a => g a-r) hc t (u.sub continuous_const)
    (fun a b m => sub_eq_zero.mpr (w a b m))).add_const r
  simpa only [observe_sub,observe_const,sub_add_cancel,zero_add] using q

theorem slack_limit (hc : 0 < c) (t : Tendsto h atTop (𝓝 k)) :
    Tendsto (fun n => gibbs (X:=Fin n) c (h n) slack) atTop (𝓝 0) := by
  obtain ⟨A,B,m⟩ := Cell.exists_minimum Δ c k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (limit_cost hc m t) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact gibbs_ge slack_nn
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => mul_nonneg (sub_nonneg.mpr (m.2.2 _ _ (in_disk _) (in_disk _)))
      (sq_nonneg _))) (occ_pos ..).le

end Macro
end HH
