module

public import Holstein.IntegralLimits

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

def poisson (L : ℝ) (k : ℕ) := exp (-L) * (L^k / k.factorial)
def envelope (L B C : ℝ) (k : ℕ) := exp (-L) * ((L*B^2)^k / k.factorial) * C^2

theorem poisson_mass (L : ℝ) : HasSum (poisson L) 1 := by
  have h : HasSum (fun n : ℕ => L^n / (n.factorial:ℝ)) (exp L) := by
    rw [Real.exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp _
  have t := h.mul_left (exp (-L))
  rw [← exp_add,neg_add_cancel,exp_zero] at t
  exact t

theorem envelope_sum (L B C : ℝ) : Summable (envelope L B C) :=
  ((Real.summable_pow_div_factorial _).mul_left _).mul_right _

theorem envelope_bound {L B C u e : ℝ} (a : 0 ≤ L) (b : 1 ≤ B)
    (d : ‖e‖ ≤ (B^k*C+|u|)^2) (p : 0 ≤ C) :
    ‖poisson L k * e‖ ≤ envelope L B (C+|u|) k := by
  have j : 0 ≤ poisson L k := by unfold poisson;positivity
  have i : B^k*C+|u| ≤ B^k*(C+|u|) := by
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ b))
  have hb := zero_le_one.trans b
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg j]
  refine (mul_le_mul_of_nonneg_left (d.trans (pow_le_pow_left₀ (by positivity) i 2)) j).trans_eq ?_
  rw [envelope,poisson,mul_pow,mul_pow,pow_right_comm B k];ring

abbrev Arrivals := ∀ k, Batch k

def fullSeries (A : Arrivals) (L : ℝ) (m : ℕ) (t c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) (k : ℕ) :=
  poisson L k * costHH (A k) m t c h x y s ρ a
def spinSeries (A : Arrivals) (L : ℝ) (m : ℕ) (c h x y : ℝ) (s : Cell.Spin)
    (ρ : Color → ℝ) (a : Color) (k : ℕ) :=
  poisson L k * costSpin (A k) m c h x y s ρ a

def coef (R : ℝ) (m : ℕ) := 2 * Phase.allowance R m
def boundHH (L R : ℝ) (m : ℕ) (v : ℝ) := envelope L m (coef R m + |v|)
def boundSpin (L v : ℝ) := envelope L 6 (1+|v|)

theorem full_series_cap (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ)
    (ρ : Color → ℝ) (a : Color) (A : Arrivals) {L : ℝ} (p : 0 ≤ L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, ‖fullSeries A L m t c h x y s ρ a k‖ ≤ boundHH L s.2 m (ρ a) k := by
  filter_upwards [cost_caps_first e hm h ρ a] with t v k
  have r : 0 < coef s.2 m := mul_pos (by norm_num) (allowance_pos ..)
  exact envelope_bound p (by exact_mod_cast hm.le : 1 ≤ (m:ℝ)) (v k (A k)).2 r.le

theorem spin_series_cap (e : Meeting c H x y s) (hm : 1 < m) (h : ℝ)
    (ρ : Color → ℝ) (a : Color) (A : Arrivals) {L : ℝ} (p : 0 ≤ L) (k : ℕ) :
    ‖spinSeries A L m c h x y s ρ a k‖ ≤ boundSpin L (ρ a) k := by
  refine envelope_bound p (by norm_num : (1:ℝ) ≤ 6) ?_ zero_le_one
  rw [mul_one]
  exact (cost_caps e hm h ρ a (A k)).2

end T5
end HH
