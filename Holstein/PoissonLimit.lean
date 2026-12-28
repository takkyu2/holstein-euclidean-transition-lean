module

public import Holstein.PoissonCosts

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

variable {L : ℝ}

def errHH (A : Arrivals) (L : ℝ) (m : ℕ) (t c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) :=
  ∑' k, fullSeries A L m t c h x y s ρ a k
def errSpin (A : Arrivals) (L : ℝ) (m : ℕ) (c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) :=
  ∑' k, spinSeries A L m c h x y s ρ a k

theorem finite_cost (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ)
    (ρ : Color → ℝ) (a : Color) (A : Arrivals) (p : 0 ≤ L) :
    (Summable (spinSeries A L m c h x y s ρ a) ∧
      ∀ k, Integrable (lossSpin (A k) m c h x y s ρ a) (A k).law) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), Summable (fullSeries A L m t c h x y s ρ a) ∧
      ∀ k, Integrable (lossHH (A k) m t c h x y s ρ a) (A k).law := by
  refine ⟨⟨Summable.of_norm_bounded (envelope_sum ..) (spin_series_cap e hm h ρ a A p),
    fun k => (cost_caps e hm h ρ a (A k)).1⟩,?_⟩
  filter_upwards [full_series_cap e hm h ρ a A p,cost_caps_first e hm h ρ a] with t v b
  exact ⟨Summable.of_norm_bounded (envelope_sum ..) v,fun k => (b k (A k)).1⟩

theorem sum_first (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ)
    (ρ : Color → ℝ) (a : Color) (A : Arrivals) (p : 0 ≤ L) :
    Tendsto (fun t => errHH A L m t c h x y s ρ a) (𝓝[>] 0)
      (𝓝 (errSpin A L m c h x y s ρ a)) :=
  tendsto_tsum_of_dominated_convergence (bound:=boundHH L s.2 m (ρ a))
    (f:=fun t => fullSeries A L m t c h x y s ρ a) (g:=spinSeries A L m c h x y s ρ a)
    (envelope_sum ..) (fun k => (integrate_first e hm h ρ a (A k)).const_mul (poisson L k))
    (full_series_cap e hm h ρ a A p)

theorem sum_second (e : Meeting c H x y s) (d : Law c f x y s ρ) (a : Color)
    (A : Arrivals) (p : 0 ≤ L) :
    Tendsto (fun m => errSpin A L m c (f m) x y s ρ a) atTop (𝓝 0) := by
  have w := tendsto_tsum_of_dominated_convergence (bound:=boundSpin L (ρ a))
    (f:=fun m => spinSeries A L m c (f m) x y s ρ a) (g:=fun _ => 0) (𝓕:=atTop)
    (envelope_sum ..) (fun k => by simpa only [spinSeries,mul_zero] using
      (integrate_second e d a (A k)).const_mul (poisson L k))
    ((eventually_gt_atTop 1).mono (fun m hm => spin_series_cap e hm (f m) ρ a A p))
  rw [tsum_zero] at w
  exact w

theorem poisson_l2 (e : Meeting c H x y s) (d : Law c f x y s ρ) (a : Color)
    (A : Arrivals) (p : 0 ≤ L) :
    Tendsto (fun m => limUnder (𝓝[>] 0) (fun t => errHH A L m t c (f m) x y s ρ a))
      atTop (𝓝 0) := by
  refine (sum_second e d a A p).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  exact (sum_first e hm (f m) ρ a A p).limUnder_eq.symm

theorem poisson_small (e : Meeting c H x y s) (d : Law c f x y s ρ) (a : Color)
    (A : Arrivals) (p : 0 ≤ L) {ε : ℝ} (q : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), errHH A L m t c (f m) x y s ρ a < ε := by
  filter_upwards [eventually_gt_atTop 1,(sum_second e d a A p).eventually_lt_const q]
    with m hm v
  exact (sum_first e hm (f m) ρ a A p).eventually_lt_const v

end T5
end HH
