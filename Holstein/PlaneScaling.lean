module

public import Holstein.PairSignal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {m L : ℕ} [NeZero m] [NeZero L] {t β μ u : ℝ}

def UniformPlane (m : ℕ) [NeZero m] (t β : ℝ) :=
  let u := exponent2 m β t
  0 < u ∧ Tendsto (fun r : ℕ => 32 * envelope2 u r) atTop (𝓝 0) ∧
  (∀ L : ℕ, ∀ [NeZero L], 3 ≤ L → ∀ μ, PlanarBound m L t β μ u ∧
    pairWeight 2 m L t β μ ≤ 32 * envelope2 u L * vol (Index 2 m L)) ∧
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, let L := phaseIndex n+3
    ∀ μ, Kubo.susceptibility (wire 2 m L) t β μ / (β * vol (Index 2 m L)) < ε

theorem plane_size (h : PlanarBound m L t β μ u) (p : u ≤ 1) :
    pairWeight 2 m L t β μ ≤ 32 * envelope2 u L * vol (Index 2 m L) := by
  obtain ⟨_,_,_,_,v⟩ := h
  rw [pairWeight,mul_comm _ (vol _)]
  refine mul_le_mul_of_nonneg_left ?_ (vol_pos _).le
  refine (avg_le fun x => ?_).trans_eq (avg_const _)
  rw [avg,div_le_iff₀ (size_pos _)]
  exact (sum_le_sum fun y _ => (le_abs_self _).trans (v x y)).trans (box_price x p)

theorem uniform_plane (m : ℕ) [NeZero m] (b : 2 ≤ β) (a : 0 ≤ t) :
    UniformPlane m t β := by
  let u := exponent2 m β t
  have v : 1 ≤ β := by linarith only [b]
  have g := zero_lt_one.trans_le v
  have z := exponent_bounds m g.le a
  have info (L : ℕ) [NeZero L] (h : 3 ≤ L) (μ : ℝ) := plane_bound m h v a μ
  have s (L : ℕ) [NeZero L] (h : 3 ≤ L) (μ : ℝ) :=
    plane_size (info L h μ) (z.2.1.trans (by norm_num))
  refine ⟨z.1,envelope_zero z.1,fun L _ h μ => ⟨info L h μ,s L h μ⟩,fun ε e => ?_⟩
  have j : Tendsto (fun n => 32 * envelope2 u (phaseIndex n+3) +
      2 / vol (Index 2 m (phaseIndex n+3))) atTop (𝓝 0) := by
    rw [← zero_add (0:ℝ)]
    exact ((envelope_zero z.1).comp ((tendsto_add_atTop_nat 3).comp phase_large)).add
      (tendsto_const_nhds.div_atTop (vol_growth (show 0 < 2 by decide) m))
  filter_upwards [j.eventually (gt_mem_nhds e)] with n l
  dsimp only
  intro μ
  have h := (phase_shape n).1
  have q := vol_pos (Index 2 m (phaseIndex n+3))
  rw [div_lt_iff₀ (mul_pos g q)]
  refine lt_of_le_of_lt (trace_control 2 m t μ b _ h).2.2.2.2.2.2.1 ?_
  rw [mul_left_comm ε β]
  apply mul_lt_mul_of_pos_left _ g
  have f := (div_lt_iff₀ q).mp (show 2 / vol (Index 2 m (phaseIndex n+3)) <
    ε - 32 * envelope2 u (phaseIndex n+3) from lt_sub_iff_add_lt'.mpr l)
  rw [sub_mul] at f
  dsimp only [u] at f
  linarith only [f,s _ h μ]

end Z8
end HH
