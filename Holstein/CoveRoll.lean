module

public import Holstein.CrestCompact
public import Holstein.WickToken

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Cove

open scoped ENNReal
open Sea

theorem choose (x : ℝ) : ∃! n : ℤ, x+Arc.step n ∈ Arc.band := by
  obtain ⟨n,h,u⟩ := existsUnique_sub_zsmul_mem_Ioc (by positivity : 0 < 2*π) x (-π)
  have t : -π + 2*π = π := by ring
  rw [t] at h u
  refine ⟨-n,?_,fun m r => ?_⟩
  · simpa [Arc.step,Arc.band,sub_eq_add_neg] using h
  apply neg_injective
  rw [neg_neg]
  exact u (-m) (by simpa [Arc.step,Arc.band] using r)

theorem roll_one (g : ℝ → ℝ≥0∞) (m : Measurable g)
    (a : ∀ x n, g (x+Arc.step n) = g x) (t : ℝ) :
    (∫⁻ u in Arc.band, g (u+t)) = ∫⁻ u in Arc.band, g u := by
  have s : MeasurableSet Arc.band := measurableSet_Ioc
  rw [← lintegral_indicator (f:=g) s,← lintegral_add_right_eq_self (Arc.band.indicator g) t]
  have h : Measurable (fun x : ℝ => Arc.band.indicator g (x+t)) :=
    (m.indicator s).comp (measurable_id.add_const _)
  rw [Sea.roll _ h]
  refine lintegral_congr fun y => ?_
  obtain ⟨n,b,u⟩ := choose (y+t)
  rw [tsum_eq_single n]
  · rw [add_right_comm,Set.indicator_of_mem b,a]
  intro i j
  rw [add_right_comm]
  exact Set.indicator_of_notMem (fun e => j (u i e)) _

end Cove
end HH
