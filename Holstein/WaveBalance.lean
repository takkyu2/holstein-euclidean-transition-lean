module

public import Holstein.WaveStack

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {s t m : ℝ}

structure Balance (B : ℝ → ℝ → ℝ → Prop) : Prop where
  flip : ∀ {s t m}, B s t m → B t s m
  halve : ∀ {s t m}, B s t m → ∃ x y, B (s/2) t x ∧ B (s/2) t y ∧ m ≤ x+y
  crude : ∀ {s t m}, B s t m → m ≤ (s+t)^2

variable {B : ℝ → ℝ → ℝ → Prop} (p : Balance B)
include p

theorem Balance.finite (N : ℕ) :
    ∀ {s t m}, 0 ≤ s → 0 ≤ t → B s t m →
      m ≤ 5*s*t + (1/2:ℝ)^N * (2*max s t)^2 := by
  induction N with
  | zero =>
    intro s t m h k e
    rw [pow_zero,one_mul]
    refine (p.crude e).trans (le_add_of_nonneg_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) ?_ _))
    linarith [le_max_left s t,le_max_right s t]
  | succ N ih =>
    have r {s t m} (h : 0 ≤ s) (k : 0 ≤ t) (j : t ≤ s) (e : B s t m) :
        m ≤ 5*s*t + (1/2:ℝ)^(N+1) * (2*max s t)^2 := by
      rw [max_eq_left j]
      by_cases a : t ≤ s/2
      · obtain ⟨x,y,g,u,l⟩ := p.halve e
        refine l.trans ((add_le_add (ih (by positivity) k g) (ih (by positivity) k u)).trans_eq ?_)
        rw [max_eq_left a,pow_succ];ring
      refine (p.crude e).trans (le_add_of_le_of_nonneg ?_ (by positivity))
      nlinarith [mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr (not_le.mp a).le)]
    intro s t m h k e
    rcases le_total t s with j|j
    · exact r h k j e
    rw [max_comm,mul_right_comm]
    exact r k h j (p.flip e)

theorem Balance.price (h : 0 ≤ s) (k : 0 ≤ t) (e : B s t m) : m ≤ 5*s*t := by
  have y := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const ((2*max s t)^2)).const_add (5*s*t)
  rw [zero_mul,add_zero] at y
  exact ge_of_tendsto y (Eventually.of_forall fun N => p.finite N h k e)

end Wave
end HH
