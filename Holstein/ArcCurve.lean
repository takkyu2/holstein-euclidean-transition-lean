module

public import Holstein.ArcUntilt

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

def radius : ℝ := 1/1000000
theorem radius_pos : 0 < radius := by norm_num [radius]

def grad (x : ℝ) := sin (untilt x)
def bend (x : ℝ) := cos (untilt x)/rate (untilt x)

theorem G_der (x : ℝ) : HasDerivAt G (grad x) x := by
  have h := (rest_der (untilt x)).comp x (untilt_der x)
  rw [mul_assoc,mul_inv_cancel₀ (rate_pos _).ne',mul_one] at h
  exact h
theorem G_cont : Continuous G :=
  continuous_iff_continuousAt.mpr fun x => (G_der x).continuousAt
theorem grad_der (x : ℝ) : HasDerivAt grad (bend x) x := by
  rw [bend,div_eq_mul_inv]
  exact (Real.hasDerivAt_sin _).comp x (untilt_der x)

theorem bend_le (x : ℝ) : -2 ≤ bend x := by
  rw [bend,le_div_iff₀ (rate_pos _)]
  unfold rate α
  linarith only [cos_le_one  (untilt x)]

theorem small (x : ℝ) : |untilt x| ≤ 2000*|x| := by
  have p : ∀ y, |(rate (untilt y))⁻¹| ≤ 2000 := by
    intro y
    rw [abs_of_pos (inv_pos.mpr (rate_pos _)),inv_eq_one_div,div_le_iff₀ (rate_pos _)]
    linarith only [(rate_bound (untilt y)).1]
  have w := from_rate untilt_der p 0 x
  have e : untilt 0 = 0 := by rw [← show tilt 0 = 0 by simp [tilt],left];simp [tilt]
  rwa [e,sub_zero,sub_zero] at w

theorem bend_strong (h : |x| ≤ 3*radius) : 100 ≤ bend x := by
  rw [bend,le_div_iff₀ (rate_pos _)]
  have r := from_rate (g:=fun y => -sin y) Real.hasDerivAt_cos (fun y => by
    rw [abs_neg];exact abs_sin_le_one y) 0 (untilt x)
  rw [cos_zero,sub_zero,one_mul] at r
  unfold radius at h
  unfold rate α
  linarith only [(abs_le.mp r).1,small x,h]

end Arc
end HH
