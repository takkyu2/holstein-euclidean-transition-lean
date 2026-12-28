module

public import Holstein.PrismReal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {f : ℂ → ℂ} {x y a b M A R s t h η : ℝ} {z : ℂ}

theorem first (p : Tiny f (η^4)) (b : Band (1/2) M f) (d : Differentiable ℂ f)
    (r : 1 ≤ M) (e : 0 < η) (t : η ≤ 1) (h : ℝ) :
    |(f h).re - (f 0).re| ≤ 10000*M*η*|h| := by
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  have u := p.down b d r e h 0
  rw [diff,Complex.ofReal_zero,zero_add] at u
  have v : 0 ≤ M := zero_le_one.trans r
  refine u.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left (show η^2 ≤ η by nlinarith) v, mul_nonneg v e.le]

theorem second (p : Tiny f (η^4)) (b : Band (1/2) M f) (d : Differentiable ℂ f)
    (r : 1 ≤ M) (e : 0 < η) (h : ℝ) :
    |(f h).re + (f (-h:ℝ)).re - 2*(f 0).re| ≤ 10000*M*η*|h|^2 := by
  have u := (Complex.abs_re_le_norm _).trans (p.twice b d r e h (-h))
  simp only [diff,Complex.ofReal_neg,neg_add_cancel,zero_add,Complex.sub_re] at u ⊢
  convert u using 2
  ring

end Prism
end HH
