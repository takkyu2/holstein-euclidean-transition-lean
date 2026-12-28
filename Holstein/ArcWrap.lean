module

public import Holstein.ArcPacket

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem scale_pos (ht : 0 < τ) : 0 < scale τ :=
  mul_pos (mul_pos (exp_pos _) ht) (core_pos _ _)

theorem scale_band (τ x : ℝ) (n : ℤ) : scale τ * weight τ (x-step n) =
    (exp (-correct τ x)*τ) * ∫ y in band, fibre τ (x-step n) y := by
  rw [weight,rem_step,rem,scale,neg_sub,Real.exp_sub,Real.exp_neg,Real.exp_neg,
    packet_value]
  have p := exp_pos (correct τ x)
  have q := exp_pos (correct τ 0)
  field_simp

theorem wrap (ht : 0 < τ) (x : ℝ) :
    HasSum (fun n : ℤ => scale τ * weight τ (x-step n)) (exp (-(τ^2)*cost x)) := by
  simp_rw [scale_band]
  rw [exact_cosine ht,← mul_assoc]
  exact (shift_sum ht x).mul_left _

theorem weight_pos (τ x : ℝ) : 0 < weight τ x := by
  apply mul_pos (exp_pos _)
  unfold packet
  exact add_pos_of_pos_of_nonneg (exp_pos _) (integral_nonneg fun y =>
    mul_nonneg (tail_nonneg τ y) (exp_pos _).le)

end Arc
end HH
