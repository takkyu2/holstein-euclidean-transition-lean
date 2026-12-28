module

public import Holstein.MarkedClock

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

def fullHH (m : ℕ) (t c h R : ℝ) (a : Color) (σ : Kinds k) (z : Tape k) (p : Draws m k) :=
  let β := scaleB m c
  factor m σ * gated t (field m h) β (endTime β z) (adjust z) (bareColor (Fin m) R a)
    (actual β σ p z)

def middleSpin (m : ℕ) (c h R : ℝ) (a : Color) (σ : Kinds k) (z : Tape k) (p : Draws m k) :=
  if sameOnly σ then fixed m c h R a z p.1 else 0

def classic (x y : ℝ) (s : Cell.Spin) (ρ : Color → ℝ) (a : Color) (σ : Kinds k) (z : Tape k) :=
  if sameOnly σ then weighted x y s ρ a z else 0

theorem first (m : ℕ) [NeZero m] (hc : 0 < c) (h R : ℝ) (a : Color) (σ : Kinds k)
    (u : Fits z) (o : 0 ≤ adjust z) (p : Draws m k) :
    Tendsto (fun t => fullHH m t c h R a σ z p) (𝓝[>] 0)
      (𝓝 (middleSpin m c h R a σ z p)) := by
  have i := scaleB_pos m hc
  have t := (color_limit (field m h) R a (u.actual_valid p σ i) (u.after i) o i
    (actual_duration _ σ p z)).const_mul (factor m σ)
  change Tendsto _ _ (𝓝 (factor m σ * reply (field m h) (endTime (scaleB m c) z)
    (insertColor (Fin m) R a) (actual (scaleB m c) σ p z))) at t
  rw [middleSpin]
  split
  · next d =>
      have e : reply (field m h) (endTime (scaleB m c) z) (insertColor (Fin m) R a)
          (actual (scaleB m c) σ p z) = fixed m c h R a z p.1 := by
        rw [same_times _ _ d];rfl
      rw [e,same_weight m d,one_mul] at t
      simpa only [fullHH,same_weight m d,one_mul] using t
  next d =>
    rw [absent d,mul_zero] at t
    exact t

def fixedCost (m k : ℕ) (R : ℝ) := (m:ℝ)^k * (2 * Phase.allowance R m)

theorem full_cap (hm : 1 < m) (hc : 0 < c) (h R : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, ∀ a : Color, ∀ σ : Kinds k, ∀ z : Tape k, ∀ p : Draws m k,
      ‖fullHH m t c h R a σ z p‖ ≤ fixedCost m k R := by
  let : NeZero m := ⟨by omega⟩
  filter_upwards [color_control (Fin m) R (field m h) (scaleB_pos m hc)] with t d k a σ z p
  have g := d _ _ _ (actual_duration _ σ p z) (actual_delay _ σ p z) a
  rw [Fintype.card_fin] at g
  rw [fullHH,norm_mul]
  exact mul_le_mul (factor_cap hm _) g (norm_nonneg _) (by positivity)

theorem middle_cap (m : ℕ) [NeZero m] (hc : 0 < c) (h : ℝ) (r : 1/3 < R)
    (a : Color) (σ : Kinds k) (u : Fits z) (p : Draws m k) :
    ‖middleSpin m c h R a σ z p‖ ≤ 6^k := by
  rw [middleSpin]
  split
  · exact fixed_cap m hc h r a u p.1
  rw [norm_zero];positivity

theorem classic_cap (e : Meeting c H x y s) (ρ : Color → ℝ) (a : Color) (σ : Kinds k)
    (u : Fits z) : ‖classic x y s ρ a σ z‖ ≤ |ρ a| := by
  rw [classic]
  split
  · exact weighted_bound e ρ a u
  rw [norm_zero];exact abs_nonneg _

end T5
end HH
