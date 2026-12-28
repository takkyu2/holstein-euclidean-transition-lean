module

public import Holstein.PrismRaise

@[expose] public section
noncomputable section

namespace HH
namespace Prism
open scoped Classical

variable {E : Type} {F : (E → ℝ) → ℝ} {δ h : ℝ} {u v : E → ℝ}

def inc (F : (E → ℝ) → ℝ) (u x : E → ℝ) := F (x+u) - F x

theorem swap (F : (E → ℝ) → ℝ) (u v x : E → ℝ) :
    inc (inc F u) v x = inc (inc F v) u x := by
  simp only [inc,add_right_comm x v u]
  ring

/-- Evaluate the two diagonals of a parallelogram at the same midpoint.
This bounds mixed increments without a dimension-dependent sum over bonds. -/
theorem Mild.rectangle (g : Mild δ F) (a : 0 ≤ h)
    (p : ∀ i, |u i| ≤ h) (q : ∀ i, |v i| ≤ h) (x : E → ℝ) :
    |inc (inc F u) v x| ≤ 2*δ*h^2 := by
  let w := fun i => (u i + v i)/2
  let t := fun i => (u i - v i)/2
  have b : ∀ i, |w i| ≤ h := by
    intro i
    unfold w
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (p i),abs_le.mp (q i)]
  have c : ∀ i, |t i| ≤ h := by
    intro i
    unfold t
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (p i),abs_le.mp (q i)]
  have i := g.chord (x+w) w _ a b
  have j := g.chord (x+w) t _ a c
  rw [show x+w+w = x+v+u by ext; simp [w];ring,add_sub_cancel_right] at i
  rw [show x+w+t = x+u by ext; simp [w,t];ring,
    show x+w-t = x+v by ext; simp [w,t];ring] at j
  unfold inc
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp i,abs_le.mp j]

theorem sum_bound (F : (E → ℝ) → ℝ) (y : E → ℝ) (p : Fin 3 → E → ℝ)
    (s : y = p 0 + p 1 + p 2) (g : ∀ i x, |inc F (p i) x| ≤ δ) (x : E → ℝ) :
    |inc F y x| ≤ 3*δ := by
  have a := g 0 x
  have b := g 1 (x+p 0)
  have c := g 2 (x+p 0+p 1)
  unfold inc at *
  rw [s,← add_assoc,← add_assoc,abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp c]

end Prism
end HH
