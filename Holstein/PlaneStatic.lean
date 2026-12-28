module

public import Holstein.PlaneCensus
public import Holstein.KuboMean

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Z8

open Word Matrix Heat Flow
variable {m L K : ℕ} [NeZero m] [NeZero L] {β t μ c k u : ℝ}
    {M : Op (Site (Index 2 m L))}

def Static (m : ℕ) [NeZero m] (t β μ : ℝ) :=
  Tendsto (fun n => Kubo.susceptibility (wire 2 m (phaseIndex n+3)) t β μ) atTop atTop ∧
    ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L → let w := wire 2 m L
      (∀ K : ℕ, trace (kernel (ham K w t μ) β * annihilate (Index 2 m L) K) = 0) ∧
      (∀ s ∈ Set.Ioo (0:ℝ) 1, Tendsto (fun K => Kubo.strip w t β μ K s)
        atTop (𝓝 (Kubo.physical w t β μ s))) ∧
      IntegrableOn (Kubo.physical w t β μ) (Set.Ioo 0 1) ∧
      Tendsto (Kubo.cut w t β μ) atTop (𝓝 (Kubo.susceptibility w t β μ))

theorem static_rise (a : Census m t β μ) (b : 2 ≤ β) : Static m t β μ := by
  have i : 1 ≤ β := by linarith
  refine ⟨?_,fun L _ h => ⟨Kubo.uncharged _ _ _ _,
    fun _ j => Kubo.interior (budget 2 m h) i t μ j,Kubo.integrable (budget 2 m h) i t μ,
    Kubo.remove (budget 2 m h) i t μ⟩⟩
  have c := (tendsto_atTop_add_const_right _ (-Kubo.toll (m + 2*((2:ℕ):ℝ)) t μ β)
    a.1).const_mul_atTop (zero_lt_one.trans_le i)
  apply tendsto_atTop_mono' atTop _ c
  filter_upwards [a.2] with n h
  obtain ⟨ρ,C,S,_,g,_,_,e,_⟩ := h
  rw [e,← sub_eq_add_neg]
  exact Kubo.static_bound (budget 2 m (phase_shape n).1) b g

end Z8
end HH
