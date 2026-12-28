module

public import Holstein.TriPure

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall

namespace Model


variable {f : ℝ → ℝ} {B y γ x : ℝ}

theorem zone_inside (b : 0 ≤ B) (z : y ∈ middle B) : zone B ∈ 𝓝 y := by
  unfold middle rangeField at z
  unfold zone rangeField
  exact Icc_mem_nhds (by linarith [z.1]) (by linarith [z.2])

theorem Ridge.slopes (r : Ridge f B y γ 0) (h : x ∈ zone B) (v : x ≠ y) :
    |slope f y x - (if y < x then 1 else 0)| ≤ γ := by
  rw [slope_def_field,div_sub' (sub_ne_zero.mpr v),abs_div,
    div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr v))]
  have g := r x h
  rw [add_zero] at g
  split
  · next t =>
      rw [max_eq_left (sub_nonneg.mpr t.le)] at g
      simpa using g
  · next t =>
      rw [max_eq_right (sub_nonpos.mpr (not_lt.mp t))] at g
      simpa using g

theorem Ridge.left (r : Ridge f B y γ 0) (b : 0 ≤ B) (z : y ∈ middle B) {α : ℝ}
    (h : HasDerivWithinAt f α (Set.Iio y) y) : |α| ≤ γ := by
  have q := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).mp h
  refine le_of_tendsto q.abs ?_
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (zone_inside b z)] with x v t
  have l : x < y := v
  simpa only [ite_eq_right l.not_gt,sub_zero] using r.slopes t l.ne

theorem Ridge.right (r : Ridge f B y γ 0) (b : 0 ≤ B) (z : y ∈ middle B) {α : ℝ}
    (h : HasDerivWithinAt f α (Set.Ioi y) y) : |α-1| ≤ γ := by
  have q := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp h
  refine le_of_tendsto (q.sub_const 1).abs ?_
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (zone_inside b z)] with x v t
  have l : y < x := v
  simpa only [ite_eq_left l] using r.slopes t l.ne'

end Model

end Wall
end HH
