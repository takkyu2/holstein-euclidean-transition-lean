module

public import Holstein.ArcSandwich

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem untilt_zero : untilt 0 = 0 := by
  apply tilt_inc.injective; rw [right];simp [tilt]
theorem G_zero : G 0 = 0 := by simp [G,untilt_zero,rest,cost]

theorem G_small (h : |x| ≤ radius) : 50*x^2 ≤ G x := by
  have p := G_pair x (-x) 100 (fun z r => bend_strong (by
    rw [abs_neg,max_self] at r;linarith only [r,h,radius_pos]))
  rw [G_even,add_neg_cancel,zero_div,G_zero] at p
  linarith only [p]

theorem monotone_half (h : 0 ≤ x) (j : x ≤ y) (u : y ≤ π) : G x ≤ G y := by
  rcases j.eq_or_lt with rfl|t
  · exact le_rfl
  obtain ⟨z,w,e⟩ := slope G_der t
  have r : 0 ≤ untilt z := tilt_inc.le_iff_le.mp (by rw [right];simp [tilt];exact h.trans w.1.le)
  have s : untilt z ≤ π := tilt_inc.le_iff_le.mp (by rw [right];simp [tilt];exact w.2.le.trans u)
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (sin_nonneg_of_nonneg_of_le_pi r s)
    (sub_nonneg.mpr t.le))

theorem outer_floor (p : radius ≤ |x|) (q : |x| ≤ π) : 50*radius^2 ≤ G x := by
  have w := (G_small (abs_of_pos radius_pos).le).trans (monotone_half radius_pos.le p q)
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h] at w
  rwa [abs_of_nonpos h,G_even] at w

def fare := radius^2
theorem fare_pos : 0 < fare := pow_pos radius_pos _

end Arc
end HH
