module

public import Holstein.OscThermal
public import Holstein.CornerField

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Z8

open Word Matrix Phase Port Relay Sew Shard

theorem low_cost (d m : ℕ) [NeZero m] {c : ℝ} (p : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 2 ≤ beta c m t ∧
      ∀ k : ℝ, |k| ≤ Δ → Osc.smallness (m+2*(d:ℝ)) t (field m t k) (beta c m t) ≤ 1/100 := by
  let g (t : ℝ) := 4*(8*(m+2*(d:ℝ))*|t| + scale m t * Δ)+16*scale m t/c
  have l : ContinuousAt g 0 := by unfold g scale;fun_prop
  have f : ContinuousAt (scale m) 0 := by unfold scale;fun_prop
  have y := (l.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))).eventually_lt_const
    (show g 0 < 1/100 by norm_num [g,scale])
  have z := (f.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))).eventually_lt_const
    (show scale m 0 < c/2 by simpa [scale] using half_pos p)
  filter_upwards [self_mem_nhdsWithin,y,z] with t h a b
  have v := scale_pos m (show 0 < t from h)
  refine ⟨(le_div_iff₀ v).mpr (by linarith),fun k j => ?_⟩
  unfold Osc.smallness field beta
  rw [abs_mul,abs_of_pos v,div_div_eq_mul_div]
  unfold g at a
  linarith only [a,mul_le_mul_of_nonneg_left j v.le]

theorem left_range {m : ℕ} [NeZero m] {h k : ℝ}
    (z : h ∈ Set.Ioo (√(Δ^2-1)) (Δ-1/32)) (e : k ∈ Set.Ico (h-1/m) h) : |k| ≤ Δ := by
  have n : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) n
  have d : 7 ≤ Δ := Cell.delta_mem.1
  exact abs_le.mpr ⟨by linarith [z.1,e.1,sqrt_nonneg (Δ^2-1)],by linarith [z.2,e.2]⟩

end Z8
end HH
