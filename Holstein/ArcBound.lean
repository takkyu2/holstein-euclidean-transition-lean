module

public import Holstein.ArcGap

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Arc

open Wave
variable {x y z s t u a b k τ : ℝ} {f g h : ℝ → ℝ}

theorem gap_bound (x y : ℝ) :
    y^2/2000 ≤ gap x y ∧ gap x y ≤ 2*y^2 := by
  have e := radial_pair (g:=fun z => α-cos (x+z)) (a:=1/1000) (b:=4) (gap_t x)
    (fun z => by unfold α;linarith [cos_le_one (x+z)])
    (fun z => by unfold α;linarith [neg_one_le_cos (x+z)]) y
  rw [show gap x 0 = 0 by simp [gap,excess]] at e
  constructor <;> linarith only [e.1,e.2]

theorem prime_bound (x y : ℝ) : |prime x y| ≤ y^2/2 := by
  have e := radial_pair (g:=fun z => sin (x+z)) (prime_t x)
    (fun z => neg_one_le_sin (x+z)) (fun z => sin_le_one (x+z)) y
  rw [show prime x 0 = 0 by simp [prime]] at e
  exact abs_le.mpr ⟨by linarith only [e.1],by linarith only [e.2]⟩

theorem excess_bound (x y : ℝ) : |excess x y| ≤ y^2/2 := by
  have e := radial_pair (g:=fun z => -cos (x+z)) (a:=-1) (b:=1) (excess_t x)
    (fun z => neg_le_neg (cos_le_one (x+z))) (fun z => by linarith [neg_one_le_cos (x+z)]) y
  rw [show excess x 0 = 0 by simp [excess]] at e
  exact abs_le.mpr ⟨by linarith only [e.1],by linarith only [e.2]⟩

end Arc
end HH
