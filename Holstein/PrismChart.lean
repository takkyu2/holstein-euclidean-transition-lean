module

public import Holstein.PrismChord

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Prism

variable {E : Type} {F : (E → ℝ) → ℝ} {A : (E → ℂ) → ℂ}
    {x y : E → ℝ} {M δ h t η p : ℝ} {n : ℕ}

def plug (A : (E → ℂ) → ℂ) (x : E → ℝ) := (A (fun i => (x i : ℂ))).re

def ray (A : (E → ℂ) → ℂ) (x y : E → ℝ) (r : ℝ) (z : ℂ) :=
  A (fun i => (x i:ℂ) + z * ((y i/r : ℝ):ℂ))

structure Patch (M u : ℝ) (A : (E → ℂ) → ℂ) : Prop where
  entire : ∀ q : ℂ → E → ℂ, (∀ i, Differentiable ℂ (fun z => q z i)) →
    Differentiable ℂ (fun z => A (q z))
  band : ∀ q, (∀ i, |(q i).im| ≤ 1/2) → ‖A q‖ ≤ M
  tiny : ∀ x : E → ℝ, ‖A (fun i => (x i:ℂ))‖ ≤ u

structure Mild (δ : ℝ) (F : (E → ℝ) → ℝ) : Prop where
  size : ∀ x, |F x| ≤ δ
  lip : ∀ x y : E → ℝ, ∀ h : ℝ, 0 ≤ h → (∀ i, |y i| ≤ h) → |F (x+y)-F x| ≤ δ*h
  chord : ∀ x y : E → ℝ, ∀ h : ℝ, 0 ≤ h → (∀ i, |y i| ≤ h) → |F (x+y)+F (x-y)-2*F x| ≤ δ*h^2

theorem Patch.line (g : Patch M (η^4) A) (x y : E → ℝ) (a : 0 < h) (w : ∀ i, |y i| ≤ h) :
    Differentiable ℂ (ray A x y h) ∧ Band (1/2) M (ray A x y h) ∧ Tiny (ray A x y h) (η^4) := by
  refine ⟨g.entire (fun z i => (x i:ℂ)+z*((y i/h:ℝ):ℂ)) (fun _ => by fun_prop),?_,?_⟩
  · intro z v
    apply g.band
    intro i
    have p : |y i/h| ≤ 1 := by rw [abs_div,abs_of_pos a];exact (div_le_one a).mpr (w i)
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) p).trans v
  intro t
  simpa only [ray,Complex.ofReal_add,Complex.ofReal_mul] using g.tiny (fun i => x i+t*(y i/h))

end Prism
end HH
