module

public import Holstein.WaveQuantile

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

variable {f g h : ℝ → ℝ}

theorem speed {a b c s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (e : a*b ≤ c^2) : √s * a ≤ c * ((1 + b⁻¹ * (s*a))/2) := by
  have j : (2*√s*a*b)^2 ≤ (c*(b+s*a))^2 := by
    calc
      _ = a*b * (4*b*(s*a)) := by rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hs.le];ring
      _ ≤ c^2 * (b+s*a)^2 := mul_le_mul e (by nlinarith [sq_nonneg (b-s*a)])
        (by positivity) (sq_nonneg _)
      _ = _ := (mul_pow ..).symm
  have v : 2*√s*a*b ≤ c*(b+s*a) := le_of_sq_le_sq j (by positivity)
  field_simp
  linarith

end Wave
end HH
