module

public import Holstein.PrismRaise

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {E : Type} {F : (E → ℝ) → ℝ} {A : (E → ℂ) → ℂ}
    {x y : E → ℝ} {M δ h t η p : ℝ} {n : ℕ}
    {z : E → ℝ} (g : Mild δ F)

include g

theorem Mild.divide (p₀ : 0 < p) : Mild (δ/p) (fun x => F x / p) := by
  constructor
  · intro x
    rw [abs_div,abs_of_pos p₀];exact div_le_div_of_nonneg_right (g.size _) p₀.le
  · intro x y h t w
    rw [← sub_div,abs_div,abs_of_pos p₀,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (g.lip x y _ t w) p₀.le
  intro x y h t w
  rw [← add_div,← mul_div_assoc,← sub_div,abs_div,abs_of_pos p₀,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (g.chord x y _ t w) p₀.le

theorem Mild.move (p : 0 ≤ h) (a : ∀ i, |y i-x i| ≤ h) : |F y - F x| ≤ δ*h := by
  simpa only [add_sub_cancel] using g.lip x (y-x) h p a

theorem Mild.uneven (p : 0 ≤ h) (a : ∀ i, |y i-x i| ≤ h)
    (b : ∀ i, |y i+z i-2*x i| ≤ h^2) :
    |F y+F z-2*F x| ≤ 2*δ*h^2 := by
  have t := g.chord x (y-x) _ p a
  rw [add_sub_cancel] at t
  have s : |F z-F (x-(y-x))| ≤ δ*h^2 := by
    refine g.move (sq_nonneg _) fun i => ?_
    rw [Pi.sub_apply,Pi.sub_apply,show z i-(x i-(y i-x i)) = y i+z i-2*x i by ring]
    exact b i
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp t,abs_le.mp s]

end Prism
end HH
