module

public import Holstein.ArcRate

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem zero_min (d : ∀ x, HasDerivAt f (x*g x) x) (m : ∀ x, 0 ≤ g x) (x) :
    f 0 ≤ f x := by
  rcases lt_trichotomy x 0 with y|rfl|y
  · obtain ⟨z,r,h⟩ := slope (g:=fun u => u*g u) d y
    have e := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg r.2.le (m z))
      (sub_nonneg.mpr y.le)
    linarith only [h,e]
  · exact le_rfl
  obtain ⟨z,r,h⟩ := slope (g:=fun u => u*g u) d y
  exact sub_nonneg.mp (h.symm ▸ (mul_nonneg (mul_nonneg r.1.le (m z)) (sub_nonneg.mpr y.le)))

theorem radial (d : ∀ x, HasDerivAt f (x*g x) x) (p : ∀ x, a ≤ g x) (x) :
    a/2*x^2 ≤ f x-f 0 := by
  have y (z : ℝ) : HasDerivAt (fun w => f w-a/2*w^2) (z*(g z-a)) z := by
    convert (d z).sub (((hasDerivAt_id' z).pow 2).const_mul (a/2)) using 1
    norm_num;ring
  have h := zero_min (g:=fun z => g z-a) y (fun z => sub_nonneg.mpr (p z)) x
  linarith only [h]

theorem radial_pair (d : ∀ x, HasDerivAt f (x*g x) x) (p : ∀ x, a ≤ g x)
    (q : ∀ x, g x ≤ b) (x) :
    a/2*x^2 ≤ f x-f 0 ∧ f x-f 0 ≤ b/2*x^2 := by
  have y (z : ℝ) : HasDerivAt (fun w => -f w) (z*(-g z)) z := by
    rw [mul_neg]; exact (d z).neg
  have h := radial (g:=fun z => -g z) y (fun z => neg_le_neg (q z)) x
  exact ⟨radial d p x,by linarith only [h]⟩

end Arc
end HH
