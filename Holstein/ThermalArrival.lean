module

public import Holstein.PoissonLimit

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

def GoodExpansion (A : Arrivals) (L : ℝ) (m : ℕ) (t c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) (ε : ℝ) :=
  Summable (fullSeries A L m t c h x y s ρ a) ∧
  (∀ k, Integrable (lossHH (A k) m t c h x y s ρ a) (A k).law) ∧
  errHH A L m t c h x y s ρ a < ε^2

theorem all_colors (e : Meeting c H x y s) (d : Law c f x y s ρ) (A : Arrivals)
    {L : ℝ} (p : 0 ≤ L) {ε : ℝ} (q : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Color,
      GoodExpansion A L m t c (f m) x y s ρ a ε := by
  have g (a : Color) := poisson_small e d a A p (sq_pos_of_pos q)
  filter_upwards [eventually_gt_atTop 1,eventually_all.mpr g] with m hm h
  apply eventually_all.mpr
  intro a
  filter_upwards [(finite_cost e hm (f m) ρ a A p).2,h a] with t y j
  exact ⟨y.1,y.2,j⟩

theorem thermal_arrivals (D : ℕ) (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s h, Meeting c H x y s ∧ Center c H (Ratio D c x y s) h ∧
      ∀ A : Arrivals, ∀ L : ℝ, 0 ≤ L → ∀ ε : ℝ, 0 < ε →
      ∀ ℓ : ℕ → ℝ, ∀ l, Tendsto ℓ atTop (𝓝 l) →
      ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Color,
        GoodExpansion A L m t c (atTilt c x y s h ℓ m) x y s (massAt (Ratio D c x y s) l) a ε := by
  obtain ⟨H,x,y,s,h,e,j,_⟩ := center_law D c hc
  exact ⟨H,x,y,s,h,e,j,fun A _ p _ q _ _ t =>
    all_colors e (law_tilt e j (exp_pos _) t) A p q⟩

theorem arrivals_far (e : Meeting c H x y s) (j : Center c H r h₀) (p : 0 < r)
    (b : Bool) (t : Tendsto ℓ atTop atTop) (u : Tendsto (far h₀ ℓ c x y s b) atTop (𝓝 H))
    (A : Arrivals) {L : ℝ} (g : 0 ≤ L) {ε : ℝ} (q : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Color,
      GoodExpansion A L m t c (far h₀ ℓ c x y s b m) x y s (pureMass b) a ε :=
  all_colors e (law_far e j p b t u) A g q

end T5
end HH
