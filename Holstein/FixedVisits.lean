module

public import Holstein.MeanSquare

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace T5

open Matrix Heat Flow Word Macro Transport EndTrace Moment Phase

variable {m k : ℕ} {h c b R : ℝ}
variable {z : Tape k} {a : Color}
variable {H x y r l : ℝ} {s : Cell.Spin} {f ℓ h₀ : ℕ → ℝ} {ρ : Color → ℝ}

open scoped Classical

def idealAt (p : Point) (z : Tape k) :=
  if Matches z then weight z * mono (bareList (spell z)) p else 0
def weighted (x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color) (z : Tape k) :=
  ((ρ a * idealAt (Phase.tip x y s a) z : ℝ):ℂ)

theorem tip_ok (e : Meeting c H x y s) (a : Color) : Phase.tip x y s a ∈ states := by
  have m := (e.colors (Phase.tip x y s a).1 (Phase.tip x y s a).2).mpr
    (by rw [Prod.mk.eta];cases a <;> simp [Phase.tip])
  exact ⟨m.1,m.2.1⟩

theorem ideal_bound (u : Fits z) {p : Point} (v : p ∈ states) : |idealAt p z| ≤ 1 := by
  rw [idealAt]
  split
  · rw [abs_mul,abs_of_pos (weight_le u).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le u).2).trans (mono_bound _ v)
  simp

theorem weighted_bound (e : Meeting c H x y s) (ρ : Color → ℝ) (a : Color) (u : Fits z) :
    ‖weighted x y s ρ a z‖ ≤ |ρ a| := by
  rw [weighted,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ideal_bound u (tip_ok e a))

theorem matched_mean (e : Meeting c H x y s) (p : Law c f x y s ρ)
    (a : Color) (u : Fits z) :
    Tendsto (fun m => univ.expect (fixed m c (f m) s.2 a z)) atTop
      (𝓝 (weighted x y s ρ a z)) := by
  rw [weighted,idealAt]
  split
  · next d =>
      have j := (angular p e.gap (by linarith [e.r_bound]) u.legal a).const_mul (weight z)
      rw [mul_left_comm] at j
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp j).congr fun m => ?_
      rw [fixed_mean,mean_clock _ _ _ _ d]
      rfl
  next d =>
    rw [mul_zero,Complex.ofReal_zero]
    refine tendsto_const_nhds.congr fun m => ?_
    rw [Fintype.expect_eq_sum_div_card,sum_eq_zero (fun i _ => failed d m c (f m) s.2 a i),zero_div]

theorem matched_l2 (e : Meeting c H x y s) (p : Law c f x y s ρ)
    (a : Color) (u : Fits z) :
    Tendsto (fun m => mse (fixed m c (f m) s.2 a z) (weighted x y s ρ a z))
      atTop (𝓝 0) :=
  concentrate (C:=6^k) (fun m => fixed_symm m c (f m) s.2 a z)
    (fun m _ => fixed_cap m e.cpos (f m) e.r_bound a u) (matched_mean e p a u)

theorem matched_cap (e : Meeting c H x y s) (ρ : Color → ℝ) (a : Color) (u : Fits z)
    (m : ℕ) [NeZero m] (h : ℝ) :
    mse (fixed m c h s.2 a z) (weighted x y s ρ a z) ≤ (6^k+|ρ a|)^2 :=
  mse_cap _ _ (fixed_cap m e.cpos h e.r_bound a u) (weighted_bound e ρ a u)

end T5
end HH
