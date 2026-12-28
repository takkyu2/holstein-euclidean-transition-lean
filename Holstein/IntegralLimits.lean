module

public import Holstein.Batch

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]
variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}
variable {H x y r l : ℝ} {s : Cell.Spin} {f ℓ h₀ : ℕ → ℝ} {ρ : Color → ℝ}
variable {σ : Kinds k}
variable {T : Batch k}

theorem batch_cap (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ) (ρ : Color → ℝ) (a : Color) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, ∀ T : Batch k, ∀ᵐ i ∂T.law,
      ‖lossHH T m t c h x y s ρ a i‖ ≤ (fixedCost m k s.2 + |ρ a|)^2 := by
  filter_upwards [first_cap e hm h ρ] with t d k T
  filter_upwards [T.allowed] with i u
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ lossHH T m t c h x y s ρ a i from mse_nn _ _)]
  exact d _ _ _ _ u.1

theorem spin_cap (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ) (ρ : Color → ℝ)
    (a : Color) (T : Batch k) :
    ∀ᵐ i ∂T.law, ‖lossSpin T m c h x y s ρ a i‖ ≤ (6^k + |ρ a|)^2 := by
  filter_upwards [T.allowed] with i u
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ lossSpin T m c h x y s ρ a i from mse_nn _ _)]
  exact second_cap e hm h ρ a (T.kinds i) u.1

theorem cost_caps (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ) (ρ : Color → ℝ)
    (a : Color) (T : Batch k) :
    Integrable (lossSpin T m c h x y s ρ a) T.law ∧
    ‖costSpin T m c h x y s ρ a‖ ≤ (6^k + |ρ a|)^2 := by
  let : NeZero m := ⟨by omega⟩
  exact bound_integral (measurable_spin T e.cpos h x y s ρ a) (spin_cap e hm h ρ a T)

theorem cost_caps_first (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ)
    (ρ : Color → ℝ) (a : Color) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, ∀ T : Batch k,
      Integrable (lossHH T m t c h x y s ρ a) T.law ∧
      ‖costHH T m t c h x y s ρ a‖ ≤ (fixedCost m k s.2+|ρ a|)^2 := by
  let : NeZero m := ⟨by omega⟩
  filter_upwards [batch_cap e hm h ρ a] with t d k T
  exact bound_integral (measurable_HH T t c h x y s ρ a) (d k T)

theorem integrate_first (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ)
    (ρ : Color → ℝ) (a : Color) (T : Batch k) :
    Tendsto (fun t => costHH T m t c h x y s ρ a) (𝓝[>] 0)
      (𝓝 (costSpin T m c h x y s ρ a)) := by
  let : NeZero m := ⟨by omega⟩
  apply tendsto_integral_filter_of_dominated_convergence
    (F:=fun t => lossHH T m t c h x y s ρ a) (f:=lossSpin T m c h x y s ρ a)
    (fun _ => (fixedCost m k s.2+|ρ a|)^2)
    (Eventually.of_forall fun t => measurable_HH T t c h x y s ρ a)
    ((batch_cap e hm h ρ a).mono fun _ d => d k T) (integrable_const _)
  filter_upwards [T.allowed] with i u
  exact first_l2 m e.cpos h s.2 a (T.kinds i) u.1 u.2 _

theorem integrate_second (e : Meeting c H x y s) (p : Law c f x y s ρ)
    (a : Color) (T : Batch k) :
    Tendsto (fun m => costSpin T m c (f m) x y s ρ a) atTop (𝓝 0) := by
  have q := tendsto_integral_filter_of_dominated_convergence
    (μ:=T.law) (l:=atTop) (F:=fun m => lossSpin T m c (f m) x y s ρ a)
    (f:=fun _ => 0) (fun _ => (6^k+|ρ a|)^2)
  rw [integral_zero] at q
  apply q
  · filter_upwards [eventually_gt_atTop 1] with m hm
    exact (cost_caps e hm (f m) ρ a T).1.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 1] with m hm
    exact spin_cap e hm (f m) ρ a T
  · exact integrable_const _
  filter_upwards [T.allowed] with i u
  exact second_l2 e p a (T.kinds i) u.1

end T5
end HH
