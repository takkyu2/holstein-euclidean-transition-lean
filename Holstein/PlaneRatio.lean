module

public import Holstein.PlaneStatic
public import Holstein.KuboUniform

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {m L K : ℕ} [NeZero m] [NeZero L] {β t μ c k u : ℝ}
    {M : Op (Site (Index 2 m L))}


theorem asymptotic_ratio {f g : ℕ → ℝ} {A : ℝ}
    (y : Tendsto g atTop atTop) (w : ∀ n, |f n - g n| ≤ A) :
    Tendsto (fun n => f n / g n) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=A)).div_atTop y) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [y.eventually (eventually_gt_atTop 0)] with n hn
  rw [Real.norm_eq_abs,← div_self hn.ne',← sub_div,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (w _) hn.le

def StaticScale (m : ℕ) [NeZero m] (t β μ : ℝ) :=
  Tendsto (fun n => let L := phaseIndex n+3
    Kubo.susceptibility (wire 2 m L) t β μ / (β * structure2 m L t β μ)) atTop (𝓝 1) ∧
  ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L → let w := wire 2 m L
    |Kubo.susceptibility w t β μ - β * structure2 m L t β μ| ≤ β * A ∧
    ∀ s ∈ Set.Ioo (0:ℝ) 1,
      |vol (Index 2 m L) * Kubo.physical w t β μ s - structure2 m L t β μ| ≤ A

theorem static_scale (a : Census m t β μ) (b : 2 ≤ β) : StaticScale m t β μ := by
  let D := m + 2*((2:ℕ):ℝ)
  have k : 0 < β := by linarith only [b]
  have r (L : ℕ) [NeZero L] (h : 3 ≤ L) :
      |Kubo.susceptibility (wire 2 m L) t β μ - β * structure2 m L t β μ| ≤
        β * Kubo.toll D t μ β ∧
      ∀ s ∈ Set.Ioo (0:ℝ) 1, |vol (Index 2 m L) * Kubo.physical (wire 2 m L) t β μ s -
        structure2 m L t β μ| ≤ Kubo.toll D t μ β := by
    obtain ⟨ρ,C,S,M,g,_,_,e⟩ := pair_census h (show 1 ≤ β by linarith only [b]) t μ 2 m
    rw [structure2,← e]
    exact ⟨Kubo.both_static (budget 2 m h) b g,fun _ p => Kubo.uniform (budget 2 m h) b g p⟩
  have n : 0 ≤ Kubo.budgetPrice D t μ β := Kubo.nonnegative
    (budget 2 m (show 3 ≤ 3 by decide)) b t μ
  exact ⟨asymptotic_ratio (a.1.const_mul_atTop k) (fun n => (r _ (phase_shape n).1).1),
    Kubo.toll D t μ β,by unfold Kubo.toll; positivity,r⟩

end Z8
end HH
