module

public import Holstein.LocalFactors

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}
variable {H x y r l : ℝ} {s : Cell.Spin} {f ℓ h₀ : ℕ → ℝ} {ρ : Color → ℝ}
variable {σ : Kinds k}

theorem first_l2 (m : ℕ) [NeZero m] (hc : 0 < c) (h R : ℝ) (a : Color) (σ : Kinds k)
    (u : Fits z) (o : 0 ≤ adjust z) (v : ℂ) :
    Tendsto (fun t => mse (fullHH m t c h R a σ z) v) (𝓝[>] 0)
      (𝓝 (mse (middleSpin m c h R a σ z) v)) :=
  mse_tendsto v (first m hc h R a σ u o)

theorem drop_spare (hm : 1 < m) (g : (Fin k → Fin m) → ℂ) (v : ℂ) :
    mse (fun p : Draws m k => g p.1) v = mse g v := by
  let : NeZero (m-1) := ⟨by omega⟩
  rw [mse,← univ_product_univ,expect_product]
  simp only [expect_const univ_nonempty,mse]

theorem second_l2 (e : Meeting c H x y s) (p : Law c f x y s ρ)
    (a : Color) (σ : Kinds k) (u : Fits z) :
    Tendsto (fun m => mse (middleSpin m c (f m) s.2 a σ z) (classic x y s ρ a σ z))
      atTop (𝓝 0) := by
  by_cases d : sameOnly σ
  · refine (matched_l2 e p a u).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with m hm
    simp only [classic,ite_eq_left d]
    rw [← drop_spare hm (fixed m c (f m) s.2 a z)]
    unfold mse
    exact expect_congr rfl fun i _ => by rw [middleSpin,ite_eq_left d]
  refine tendsto_const_nhds.congr fun m => ?_
  simp [mse,middleSpin,classic,d]

theorem first_cap (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ) (ρ : Color → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, ∀ a : Color, ∀ σ : Kinds k, ∀ z : Tape k, Fits z →
    mse (fullHH m t c h s.2 a σ z) (classic x y s ρ a σ z) ≤
      (fixedCost m k s.2 + |ρ a|)^2 := by
  let : NeZero m := ⟨by omega⟩
  let : NeZero (m-1) := ⟨by omega⟩
  filter_upwards [full_cap hm e.cpos h s.2] with t d k a σ z u
  exact mse_cap _ _ (d k a σ z) (classic_cap e ρ a σ u)

theorem second_cap (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ) (ρ : Color → ℝ)
    (a : Color) (σ : Kinds k) (u : Fits z) :
    mse (middleSpin m c h s.2 a σ z) (classic x y s ρ a σ z) ≤ (6^k + |ρ a|)^2 := by
  let : NeZero m := ⟨by omega⟩
  let : NeZero (m-1) := ⟨by omega⟩
  exact mse_cap _ _ (middle_cap m e.cpos h e.r_bound a σ u) (classic_cap e ρ a σ u)

end T5
end HH
