module

public import Holstein.Tricolor

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


theorem select_field {a b H r : ℝ} (l : a < H) (u : H < b)
    (p : 0 < r) (q : r < 1) (f : ℕ → ℝ → ℝ)
    (c : ∀ n, 0 < n → Continuous (f n))
    (v : ∀ x ∈ Set.Ico a H, Tendsto (fun n => f n x) atTop (𝓝 0))
    (w : ∀ x ∈ Set.Ioc H b, Tendsto (fun n => f n x) atTop (𝓝 1)) :
    ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 H) ∧ ∀ᶠ n in atTop, f n (h n) = r := by
  let s := fun n => Set.Icc a b ∩ {x | f n x = r}
  have e (ε) (he : 0 < ε) :
      ∀ᶠ n in atTop, ∃ x ∈ s n, dist x H < ε := by
    let x := max a (H-ε/2)
    let y := min b (H+ε/2)
    have d : x ∈ Set.Ico a H := ⟨le_max_left _ _,max_lt l (by linarith)⟩
    have g : y ∈ Set.Ioc H b := ⟨lt_min u (by linarith),min_le_left _ _⟩
    filter_upwards [eventually_gt_atTop 0,(v x d).eventually (gt_mem_nhds p),
      (w y g).eventually (lt_mem_nhds q)] with n hn hn₁ hn₂
    obtain ⟨t,ht,ft⟩ := intermediate_value_Icc (d.2.le.trans g.1.le)
      (c n hn).continuousOn (show r ∈ Set.Icc (f n x) (f n y) from ⟨le_of_lt hn₁,le_of_lt hn₂⟩)
    refine ⟨t,⟨⟨d.1.trans ht.1,ht.2.trans g.2⟩,ft⟩,?_⟩
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1,show H-ε/2 ≤ x from le_max_right _ _],
      by linarith [ht.2,show y ≤ H+ε/2 from min_le_right _ _]⟩
  have step (n : ℕ) :
      ∃ h, 0 < n → (s n).Nonempty → h ∈ s n ∧ ∀ y ∈ s n, dist h H ≤ dist y H := by
    by_cases d : 0 < n ∧ (s n).Nonempty
    · have co : IsCompact (s n) :=
        isCompact_Icc.inter_right (isClosed_eq (c n d.1) continuous_const)
      obtain ⟨h,j,g⟩ := co.exists_isMinOn d.2
        (show Continuous (fun x => dist x H) by fun_prop).continuousOn
      exact ⟨h,fun _ _ => ⟨j,fun _ b => g b⟩⟩
    exact ⟨H,fun a b => (d ⟨a,b⟩).elim⟩
  choose h d using step
  refine ⟨h,Metric.tendsto_nhds.mpr (fun ε he => ?_),?_⟩
  · filter_upwards [eventually_gt_atTop 0,e ε he] with n hn ht
    obtain ⟨t,g,b⟩ := ht
    exact ((d n hn ⟨t,g⟩).2 t g).trans_lt b
  filter_upwards [eventually_gt_atTop 0,e 1 zero_lt_one] with n hn ht
  obtain ⟨t,g,_⟩ := ht
  exact (d n hn ⟨t,g⟩).1.2

end Macro
end HH
