module

public import Holstein.CellRate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


variable {c k : ℝ} {A B : Cell.Spin} {h : ℕ → ℝ}

theorem limit_cost (hc : 0 < c) (m : Cell.Minimizes Δ c k A B) (t : Tendsto h atTop (𝓝 k)) :
    Tendsto (fun n => gibbs c (h n)
      (defect (X:=Fin n) c k (Cell.freeCell Δ c k A B))) atTop (𝓝 0) := by
  have q := (rate_limit c).add ((t.sub_const k).abs.const_mul 4)
  simp only [sub_self,abs_zero,mul_zero,add_zero] at q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact gibbs_ge (defect_nn m.2.2)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact quantitative (Fin n) hc (h n) m.1 m.2.1 k

theorem pressure_limit (hc : 0 < c) (m : Cell.Minimizes Δ c k A B)
    (t : Tendsto h atTop (𝓝 k)) :
    Tendsto (fun n => pressure (Fin n) c (h n) / (c * size (Fin n)))
      atTop (𝓝 (Δ - Cell.freeCell Δ c k A B)) := by
  let f := Cell.freeCell Δ c k A B
  have l := ((t.sub_const k).abs.const_mul 2).const_sub (Δ - f)
  have u := ((rate_limit c).const_add (Δ - f)).add ((t.sub_const k).abs.const_mul 2)
  simp only [sub_self,abs_zero,mul_zero,add_zero,sub_zero] at l u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact lower_moving _ hc _ _ m.1 m.2.1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let : NeZero n := ⟨hn.ne'⟩
    exact (le_add_of_nonneg_right (gibbs_ge (defect_nn m.2.2))).trans
      (estimate_moving _ hc _ _ f)

theorem two_stage (hc : 0 < c) (m : Cell.Minimizes Δ c k A B) (t : Tendsto h atTop (𝓝 k)) :
    Tendsto (fun n => logZ (EndTrace.completeCell (Fin n) (size (Fin n) * J * h n))
      (c / (size (Fin n) * J)) / (c * size (Fin n))) atTop
      (𝓝 (Δ - Cell.freeCell Δ c k A B)) ∧
    Tendsto (fun n => gibbs c (h n)
      (defect (X:=Fin n) c k (Cell.freeCell Δ c k A B))) atTop (𝓝 0) := by
  refine ⟨?_,limit_cost hc m t⟩
  simpa only [pressure_eq,spinBeta] using pressure_limit hc m t

end Macro
end HH
