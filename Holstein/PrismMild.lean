module

public import Holstein.PrismChart

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {E : Type} {F : (E → ℝ) → ℝ} {A : (E → ℂ) → ℂ}
    {x y : E → ℝ} {M δ h t η p : ℝ} {n : ℕ}

theorem Patch.flat (g : Patch M (η^4) A) (r : 1 ≤ M) (e : 0 < η) (t : η ≤ 1)
    (x y : E → ℝ) (a : 0 ≤ h) (w : ∀ i, |y i| ≤ h) :
    |plug A (x+y) - plug A x| ≤ (10000*M*η)*h ∧
      |plug A (x+y)+plug A (x-y)-2*plug A x| ≤ (10000*M*η)*h^2 := by
  rcases a.eq_or_lt with f|f
  · subst h
    have c : y = 0 := funext fun i => abs_nonpos_iff.mp (w i)
    simp [c,two_mul]
  obtain ⟨d,b,p⟩ := g.line x y f w
  have i : (ray A x y h 0).re = plug A x := by simp [ray,plug]
  have j : (ray A x y h h).re = plug A (x+y) := by
    simp only [ray,plug,Pi.add_apply,Complex.ofReal_add,← Complex.ofReal_mul,mul_div_cancel₀ _ f.ne']
  have k : (ray A x y h (-h:ℝ)).re = plug A (x-y) := by
    simp only [ray,plug,Pi.sub_apply,Complex.ofReal_add,Complex.ofReal_neg,neg_mul,← Complex.ofReal_mul,
      mul_div_cancel₀ _ f.ne',sub_eq_add_neg]
  simpa only [i,j,k,abs_of_pos f] using And.intro (first p b d r e t h) (second p b d r e h)

theorem Patch.mild (g : Patch M (η^4) A) (r : 1 ≤ M) (e : 0 < η) (t : η ≤ 1)
    (a : 10000*M*η ≤ δ) : Mild δ (plug A) := by
  constructor
  · intro x
    refine ((Complex.abs_re_le_norm _).trans (g.tiny x)).trans ?_
    refine (show η^4 ≤ η by simpa using pow_le_pow_of_le_one e.le t (show 1 ≤ 4 by decide)).trans ?_
    linarith only [a,mul_le_mul_of_nonneg_right r e.le,e]
  · intro x y h u w
    exact (g.flat r e t x y u w).1.trans (mul_le_mul_of_nonneg_right a u)
  intro x y h u w
  exact (g.flat r e t x y u w).2.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _))

end Prism
end HH
