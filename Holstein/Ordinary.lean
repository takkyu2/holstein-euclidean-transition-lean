module

public import Holstein.NoVisits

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

def Small (A : Arrivals) (L : ℝ) (m : ℕ) (t c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) (δ : ℝ) :=
  Summable (fun k => fullSeries A L m t c h x y s ρ a (k+1)) ∧
  (∀ k, Integrable (lossHH (A (k+1)) m t c h x y s ρ a) (A (k+1)).law) ∧
  ordinaryError A L m t c h x y s ρ a < δ^2

theorem complete_arrivals (e : Meeting c H x y s) (d : Law c f x y s ρ) (A : Arrivals)
    {L : ℝ} (p : 0 ≤ L) (δ : Color → ℝ) (q : ∀ a, 0 < δ a) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Color,
      Small A L m t c (f m) x y s ρ a (δ a) := by
  have h (a : Color) := poisson_small e d a A p (half_pos (sq_pos_of_pos (q a)))
  have j (a : Color) := empty_small e d a L (half_pos (sq_pos_of_pos (q a)))
  filter_upwards [eventually_gt_atTop 1,eventually_all.mpr h,eventually_all.mpr j] with m hm v u
  apply eventually_all.mpr
  intro a
  filter_upwards [(finite_cost e hm (f m) ρ a A p).2,v a,u a] with t r b g
  refine ⟨(summable_nat_add_iff 1).mpr r.1,fun k => r.2 (k+1),?_⟩
  exact (ordinary_bound _ _ _ _ _ _ _ _ _ _ _ r.1).trans_lt
    ((add_lt_add g b).trans_eq (add_halves _))

theorem T5_center (D : ℕ) (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s h, Meeting c H x y s ∧ Center c H (Ratio D c x y s) h ∧
      ∀ A : Arrivals, ∀ L : ℝ, 0 ≤ L → ∀ ε : ℝ, 0 < ε →
      ∀ ℓ : ℕ → ℝ, ∀ l, Tendsto ℓ atTop (𝓝 l) →
      let ρ := massAt (Ratio D c x y s) l
      ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Color,
        Small A L m t c (atTilt c x y s h ℓ m) x y s ρ a (ε * ρ a) := by
  obtain ⟨H,x,y,s,h,e,j,_⟩ := center_law D c hc
  refine ⟨H,x,y,s,h,e,j,fun A _ p ε q ℓ l t => ?_⟩
  exact complete_arrivals e (law_tilt e j (exp_pos _) t) A p _
    (fun a => mul_pos q (massAt_pos (exp_pos _) l a))

theorem T5_tail (e : Meeting c H x y s) (j : Center c H r h₀) (p : 0 < r)
    (b : Bool) (t : Tendsto ℓ atTop atTop) (u : Tendsto (far h₀ ℓ c x y s b) atTop (𝓝 H))
    (A : Arrivals) {L : ℝ} (g : 0 ≤ L) {ε : ℝ} (q : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : Color,
      Small A L m t c (far h₀ ℓ c x y s b m) x y s (pureMass b) a ε :=
  complete_arrivals e (law_far e j p b t u) A g (fun _ => ε) (fun _ => q)

end T5
end HH
