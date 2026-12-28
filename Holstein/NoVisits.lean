module

public import Holstein.EmptyLimit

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

def unmarked (m : ℕ) (t c h R : ℝ) (a : Color) :=
  combined t (field m h) (scaleB m c) (bareColor (Fin m) R a)
def emptySpin (m : ℕ) (c h R : ℝ) (a : Color) :=
  (chrono c h (insertColor (Fin m) R a) [] : ℂ)
def emptyCost (L : ℝ) (v z : ℂ) := poisson L 0 * ‖z - v‖^2

theorem empty_first (m : ℕ) [NeZero m] (hc : 0 < c) (h R : ℝ) (a : Color) :
    Tendsto (fun t => unmarked m t c h R a) (𝓝[>] 0) (𝓝 (emptySpin m c h R a)) := by
  have t := empty_limit (field m h) (scaleB_pos m hc) (allowance_pos ..)
    (color_cap (Fin m) R a)
  rw [full_projection] at t
  have e : normObservable (field m h) (scaleB m c) (insertColor (Fin m) R a) [] =
      emptySpin m c h R a := by
    simp only [normObservable,observable,weights,List.map_nil,List.prod_nil,one_mul,
      durationSpin,List.sum_nil,add_zero,emptySpin,chrono,Moment.rest,sub_zero,mul_one,
      evolve,agenda]
    rfl
  rw [e] at t
  exact t

theorem empty_second (e : Meeting c H x y s) (d : Law c f x y s ρ) (a : Color) :
    Tendsto (fun m => emptySpin m c (f m) s.2 a) atTop (𝓝 (ρ a:ℂ)) :=
  Complex.continuous_ofReal.continuousAt.tendsto.comp
    (angular_mass d e.gap (by linarith [e.r_bound]) a)

theorem empty_small (e : Meeting c H x y s) (d : Law c f x y s ρ) (a : Color)
    (L : ℝ) {ε : ℝ} (g : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      emptyCost L (ρ a) (unmarked m t c (f m) s.2 a) < ε := by
  have i := (((empty_second e d a).sub_const (ρ a:ℂ)).norm.pow 2).const_mul (poisson L 0)
  rw [sub_self,norm_zero,zero_pow (by decide : 2≠0),mul_zero] at i
  filter_upwards [eventually_gt_atTop 0,i.eventually_lt_const g] with m hm u
  let : NeZero m := ⟨hm.ne'⟩
  exact ((((empty_first m e.cpos (f m) s.2 a).sub_const (ρ a:ℂ)).norm.pow 2).const_mul
    (poisson L 0)).eventually_lt_const u

def ordinaryError (A : Arrivals) (L : ℝ) (m : ℕ) (t c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) :=
  emptyCost L (ρ a) (unmarked m t c h s.2 a) +
    ∑' k : ℕ, fullSeries A L m t c h x y s ρ a (k+1)

theorem ordinary_bound (A : Arrivals) (L : ℝ) (m : ℕ) (t c h x y : ℝ)
    (s : Cell.Spin) (ρ : Color → ℝ) (a : Color)
    (v : Summable (fullSeries A L m t c h x y s ρ a)) :
    ordinaryError A L m t c h x y s ρ a ≤
      emptyCost L (ρ a) (unmarked m t c h s.2 a) + errHH A L m t c h x y s ρ a := by
  have r : 0 ≤ fullSeries A L m t c h x y s ρ a 0 :=
    mul_nonneg (by unfold poisson;positivity) (integral_nonneg fun _ => mse_nn _ _)
  rw [ordinaryError,errHH,v.tsum_eq_zero_add]
  exact add_le_add le_rfl (le_add_of_nonneg_left r)

end T5
end HH
