module

public import Holstein.PrismPartition

@[expose] public section
noncomputable section

namespace HH
namespace Prism
open scoped Classical

variable {E : Type} {F : (E → ℝ) → ℝ} {δ h : ℝ} {u v : E → ℝ}

variable (P : Fin 3 → E → Prop)
    (sep : ∀ s t, s ≠ t → ∀ i, P s i → ¬P t i)
    (g : ∀ s x, Mild δ (fun y => F (freeze (P s) x y)))

include sep g

theorem part_first (a : 0 ≤ h) (q : ∀ i, |u i| ≤ h) (k : Fin 3) (x : E → ℝ) :
    |inc F (piece P u k) x| ≤ δ*h := by
  obtain ⟨s,i,_⟩ := omit_pair k k
  have j := (g s x).lip x _ _ a (part_le P a q k)
  rw [freeze_add _ _ (part_zero P sep u i),freeze_self] at j
  exact j

theorem part_second (a : 0 ≤ h) (q : ∀ i, |u i| ≤ h) (k l : Fin 3) (x : E → ℝ) :
    |inc (inc F (piece P u k)) (piece P u l) x| ≤ 2*δ*h^2 := by
  obtain ⟨s,i,j⟩ := omit_pair k l
  have t := (g s x).rectangle a (part_le P a q k) (part_le P a q l) x
  simp only [inc,freeze_add _ _ (part_zero P sep u i),freeze_add _ _ (part_zero P sep u j),
    freeze_self] at t
  exact t

/-- Each of the nine second differences can use its own cut and base point.
The constant eighteen covers the two diagonals in each difference. -/
theorem reconstruct {D : ℝ} (n : 0 ≤ δ) (b : 18*δ ≤ D) : Mild D F := by
  constructor
  · intro x
    have t := (g 0 x).size x
    rw [freeze_self] at t
    exact t.trans (by linarith)
  · intro x y h a q
    refine (sum_bound F y _ (parts P y) (part_first P sep g a q) x).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) a
  intro x y h a q
  have k (i : Fin 3) (z) :
      |inc (inc F y) (piece P y i) z| ≤ 3*(2*δ*h^2) := by
    rw [swap]
    exact sum_bound _ _ _ (parts P y) (part_second P sep g a q i) z
  have u := sum_bound _ _ _ (parts P y) k (x-y)
  unfold inc at u
  rw [sub_add_cancel] at u
  rw [show F (x+y)+F (x-y)-2*F x = F (x+y)-F x-(F x-F (x-y)) by ring]
  exact u.trans (by linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg h)])

end Prism
end HH
