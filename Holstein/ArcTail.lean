module

public import Holstein.ArcLower
public import Holstein.ArcBase

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

open scoped Classical

def tail (τ y : ℝ) := if y ∈ inside then (0:ℝ) else exp (-(τ^2)*G y) / core τ 0

theorem tail_nonneg (τ x : ℝ) : 0 ≤ tail τ x := by
  unfold tail;split
  · exact le_rfl
  exact (div_pos (exp_pos _) (core_pos _ _)).le

theorem tail_even (τ x : ℝ) : tail τ (-x) = tail τ x := by
  have e : -x ∈ inside ↔ x ∈ inside := by
    change -x ∈ Set.Icc (-radius) radius ↔ x ∈ Set.Icc (-radius) radius
    rw [Set.mem_Icc,Set.mem_Icc,← abs_le,← abs_le,abs_neg]
  simp only [tail,e,G_even]

theorem tail_small :
    ∃ D : ℝ, 0 < D ∧ ∀ τ x : ℝ, |x| ≤ π → tail τ x ≤ D*exp (-fare*τ^2) := by
  obtain ⟨δ,p,h⟩ := core_floor
  refine ⟨δ⁻¹,inv_pos.mpr p,fun τ x r => ?_⟩
  unfold tail
  split
  · positivity
  next w =>
    have l : radius ≤ |x| := le_of_not_ge fun t => w (abs_le.mp t)
    rw [div_le_iff₀ (core_pos _ _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h τ) (by positivity))
    rw [show δ⁻¹*exp (-fare*τ^2)*(δ*exp (-(τ^2)*fare)) =
      exp (-fare*τ^2)*exp (-(τ^2)*fare) by field_simp,← exp_add,exp_le_exp]
    have q := outer_floor l r
    unfold fare
    linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg τ),
      mul_nonneg (sq_nonneg τ) (sq_nonneg radius)]

end Arc
end HH
