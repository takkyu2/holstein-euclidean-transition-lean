module

public import Holstein.PlaneLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Word Matrix Heat Flow

def NoCondensate (m : ℕ) [NeZero m] (t β : ℝ) :=
  ∃ u > 0, Tendsto (fun r : ℕ => 32 * envelope2 u r) atTop (𝓝 0) ∧
    ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L → ∀ μ, PlanarBound m L t β μ u

/-- Uniform in chemical potential and on odd and even tori. -/
theorem no_condensation (m : ℕ) [NeZero m] {β t : ℝ} (b : 1 ≤ β) (a : 0 ≤ t) :
    NoCondensate m t β := by
  have p := (exponent_bounds m (zero_le_one.trans b) a).1
  exact ⟨_,p,envelope_zero p,fun _ _ h => plane_bound m h b a⟩

theorem planar_fraction (m : ℕ) [NeZero m] {β t : ℝ} (b : 1 ≤ β) (a : 0 ≤ t)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ μ,
      ∃ M : Op (Site (Index 2 m L)), BareMatrix m L t β μ M ∧
        ∀ v, 0 ≤ ev v M ∧ ev v M ≤ ε * vol (Index 2 m L) * mass v := by
  obtain ⟨u,_,z,f⟩ := no_condensation m b a
  filter_upwards [eventually_ge_atTop 3,z.eventually (gt_mem_nhds p)] with L h q _ μ
  obtain ⟨M,k,_,g,_⟩ := f L h μ
  refine ⟨M,k,fun v => ⟨(g v).1,(g v).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt q)
    (mul_nonneg (by norm_num) (size_nn _))) (mass_nonneg _)

end Z8
end HH
