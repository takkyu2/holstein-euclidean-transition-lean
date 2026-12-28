module

public import Holstein.WaveTilt

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Wave

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V W : E → ℝ} {d v w x : E} {a b k : ℝ} {I J : Submodule ℝ E} {l : List E}
variable {Z : E → ℝ} {s t m n : ℝ}
variable {P Q : E → ℝ} {R C : ℝ}
variable {j o : List E} {A B : E → ℝ≥0∞}

theorem Stiff.moment (p : Stiff (space l) k U) (h : Twin U U) (b : basis l) (v : E) :
    reduce l U 0 - reduce l (tilt v U) 0 ≤ ‖v‖^2/(2*k) := by
  have a := (p.law le_rfl b).1
  have i := ((p.tilt_of v).law le_rfl b).1
  have j := ((p.tilt_of (-v)).law le_rfl b).1
  have t : -(‖v‖^2/k) ≤ reduce l (tilt v U) 0 + reduce l (tilt (-v) U) 0 - 2*reduce l U 0 := by
    refine transmit i j a (fun x w r => ?_) _
    have q := p.bond w r x
    simp only [chord] at q
    simp only [tilt,inner_add_right,inner_neg_left,inner_sub_right]
    linarith only [q,tilt_cost p.pos v w]
  have e := (h.tilt_of v).reduce_of l 0
  rw [neg_zero] at e
  rw [e] at t
  rw [show ‖v‖^2/(2*k)=‖v‖^2/k/2 by rw [div_div,mul_comm]]
  linarith only [t]

theorem Stiff.tilt_exp (p : Stiff (space l) k U) (h : Twin U U) (b : basis l) (v : E)
    (g : ‖v‖^2 ≤ 2*k*s) :
    exp (-reduce l (tilt v U) 0) ≤ exp s * exp (-reduce l U 0) := by
  rw [← exp_add,exp_le_exp]
  have e := (p.moment h b v).trans ((div_le_iff₀ (mul_pos (by norm_num) p.pos)).mpr
    (show ‖v‖^2 ≤ s*(2*k) by linarith only [g]))
  linarith only [e]

end Wave
end HH
