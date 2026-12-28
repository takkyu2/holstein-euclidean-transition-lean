module

public import Holstein.InfiniteT2

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Flow

variable {v : ℝ → ℕ → ℂ} {f : ℝ → ℂ} {u : ℕ → ℂ}

theorem comparison_cauchy
    (p : ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (v t) atTop (𝓝 (f t)))
    (d : Tendsto (fun q => dist (v q.1 q.2) (u q.2)) joint (𝓝 0)) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h : 0 < ε/4 := by positivity
  obtain ⟨t,a,b⟩ := (p.and (d.eventually_lt_const h).curry).exists
  obtain ⟨n,hn⟩ := eventually_atTop.1 (b.and (Metric.tendsto_nhds.mp a _ h))
  refine ⟨n, fun i hi j hj => ?_⟩
  have r (i) (m : n ≤ i) : dist (u i) (f t) < ε/2 := by
    have x := (hn i m).1
    change dist (v t i) (u i) < ε/4 at x
    linarith only [x,(hn i m).2,dist_triangle_left (u i) (f t) (v t i),dist_comm (v t i) (f t)]
  exact lt_of_le_of_lt (dist_triangle_right _ _ (f t)) (by linarith only [r i hi,r j hj])

theorem comparison_limit
    (p : ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (v t) atTop (𝓝 (f t)))
    (d : Tendsto (fun q => dist (v q.1 q.2) (u q.2)) joint (𝓝 0)) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧
      Tendsto f (𝓝[>] 0) (𝓝 (limUnder atTop u)) := by
  have r := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (comparison_cauchy p d))
  refine ⟨r,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [p,(d.eventually_lt_const (half_pos hε)).curry] with t a b
  exact lt_of_le_of_lt (le_of_tendsto (a.dist r) (b.mono fun _ l => l.le)) (half_lt_self hε)

end Word
end HH
