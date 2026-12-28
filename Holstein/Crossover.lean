module

public import Holstein.Outer

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Z8

open Flow Heat Macro

variable {c H x y r B δ : ℝ} {s : Cell.Spin} {f : ℕ → ℝ}

theorem density_band (d : ℕ) (hc : 1000000 ≤ c) (e : Meeting c H x y s)
    (a : Center c H (Ratio d c x y s) f) (h : 0 < δ) :
    ∃ B > 0, ∀ᶠ m in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
      InBand d m c t (f m) B (zc x y + δ) (s.1 - δ) := by
  obtain ⟨B,w⟩ := test_width d c (Ratio d c x y s) h
  refine ⟨B,w.1,?_⟩
  filter_upwards [crossover d (by linarith : 1 ≤ c) e a (exp_pos _) w] with m u
  intro inst
  exact u.mono fun _ p => p.band

theorem gap_window (d : ℕ) (c : ℝ) (hc : 1000000 ≤ c) :
    ∃ H x y s f, Meeting c H x y s ∧ Center c H (Ratio d c x y s) f ∧
      ∀ δ > 0, ∃ B > 0,
        Tendsto (fun m => testField c (f m) (-B) m) atTop (𝓝 H) ∧
        Tendsto (fun m => testField c (f m) B m) atTop (𝓝 H) ∧
        (∀ m : ℕ, testField c (f m) B m - testField c (f m) (-B) m = 2*B/(c*m)) ∧
        ∀ᶠ m in atTop, ∀ [NeZero m], ∀ᶠ t in 𝓝[>] (0:ℝ),
          InBand d m c t (f m) B (zc x y + δ) (s.1 - δ) ∧
          ∀ n, 4/5 - 2*δ <
            excessAt d m c t (testField c (f m) B m) n -
            excessAt d m c t (testField c (f m) (-B) m) n := by
  obtain ⟨H,x,y,s,f,e,q,_⟩ := center_law d c hc
  refine ⟨H,x,y,s,f,e,q,fun δ h => ?_⟩
  obtain ⟨B,p,a⟩ := density_band d hc e q h
  refine ⟨B,p,test_limit e.cpos q.1 _,test_limit e.cpos q.1 _,
    fun m => by unfold testField;ring,?_⟩
  filter_upwards [a] with m g
  intro inst
  filter_upwards [g] with t k
  refine ⟨k,fun n => ?_⟩
  have r := e.q_bound.1
  unfold jump at r
  linarith only [k.1.2.2.2.2.1 n _ le_rfl,k.1.2.2.2.2.2 n _ le_rfl,r]

end Z8
end HH
