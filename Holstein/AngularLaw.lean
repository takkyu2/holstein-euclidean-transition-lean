module

public import Holstein.Angular

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment


open Color
variable {c H x y r l : ℝ} {s : Cell.Spin} {h ℓ f : ℕ → ℝ} {ρ : Color → ℝ}
    {w : Text} {q : Visits}

def sampled (X : Type) [Fintype X] [DecidableEq X] (c h R : ℝ) (b : Color) (q : Visits) :=
  chrono c h (insertColor X R b) q / chrono c h (insertColor X R b) []

theorem angular_mass (u : Law c f x y s ρ) (v : 3/4 ≤ wc x y) (a : 0 < s.2) (b : Color) :
    Tendsto (fun n => chrono c (f n) (insertColor (Fin n) s.2 b) []) atTop (𝓝 (ρ b)) := by
  have z : Legal [] := by simp [Moment.Legal,Moment.rest]
  simpa only [bareList,List.map_nil,mono,List.prod_nil,mul_one] using angular u v a z b

theorem sample_limit (u : Law c f x y s ρ) (v : 3/4 ≤ wc x y) (a : 0 < s.2) (z : Legal q)
    (b : Color) (p : 0 < ρ b) :
    Tendsto (fun n => sampled (Fin n) c (f n) s.2 b q)
      atTop (𝓝 (mono (bareList q) (tip x y s b))) := by
  have d := (angular u v a z b).div (angular_mass u v a b) p.ne'
  rw [mul_div_cancel_left₀ _ p.ne'] at d
  exact d

theorem color_sampling (d : ℕ) (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s h, Meeting c H x y s ∧ Center c H (Ratio d c x y s) h ∧
      ∀ ℓ : ℕ → ℝ, ∀ l, Tendsto ℓ atTop (𝓝 l) → ∀ b : Color,
      (∀ᶠ n in atTop, 0 < chrono c (atTilt c x y s h ℓ n) (insertColor (Fin n) s.2 b) []) ∧
      ∀ q : Visits, Legal q →
      Tendsto (fun n => sampled (Fin n) c (atTilt c x y s h ℓ n) s.2 b q)
        atTop (𝓝 (mono (bareList q) (tip x y s b))) := by
  obtain ⟨H,x,y,s,h,e,a,_⟩ := center_law d c hc
  refine ⟨H,x,y,s,h,e,a,fun ℓ l t b => ?_⟩
  have m := law_tilt e a (exp_pos _) t
  have p := massAt_pos (show 0 < Ratio d c x y s from exp_pos _) l b
  have r : 0 < s.2 := by linarith [e.r_bound]
  exact ⟨(angular_mass m e.gap r b).eventually (lt_mem_nhds p),
    fun _ z => sample_limit m e.gap r z b p⟩

end Phase
end HH
