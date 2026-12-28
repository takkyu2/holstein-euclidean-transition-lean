module

public import Holstein.ThermalLimit
public import Holstein.Protocol

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat

variable {c : ℝ}

theorem scale_law (d m : ℕ) [NeZero m] (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 4 ≤ beta c m t ∧ ∀ h, |h| ≤ Δ → ∀ n : ℕ,
      |beta c m t * press d m t (beta c m t) (field m t h) n -
       Flow.logZ (Flow.spin (wire d m (n+3)) (m*J*h)) (c/(m*J)) / vol (Index d m (n+3))| < ε := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  let D := m+2*(d:ℝ)
  let b := c/(m*J)
  have hb : 0 < b := div_pos (zero_lt_one.trans_le hc) (mul_pos hm J_pos)
  have g : Tendsto (beta c m) (𝓝[>] 0) atTop := by
    refine (cold hb).congr' (Eventually.of_forall fun t => ?_)
    simp only [b,beta,scale,div_eq_mul_inv,mul_inv]
    ring
  have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have s : Tendsto (fun t => 2052*D*t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((l.pow 2).const_mul (2052*D))
  have q : Tendsto (fun t => b*traceRate D*t/2 + 4*exp (-beta c m t/4))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((l.const_mul (b*traceRate D)).div_const 2).add ((cold_tail g).const_mul 4))
  filter_upwards [eventually_mem_nhdsWithin,s.eventually_lt_const zero_lt_one,
    q.eventually_lt_const hε] with t ht hs p
  exact ⟨(regime d m ht hc hs.le).1,fun _ h n =>
    (protocol_bound d m ht hc hs.le h n).trans_lt p⟩

end Z8
end HH
