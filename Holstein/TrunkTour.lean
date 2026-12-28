module

public import Holstein.TrunkWalk

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Trunk

open scoped ENNReal
open Period Z8 Grove
variable {d L b n m r s D : ℕ} {x y z : Sites d L}
    {A B C X Y Z : Finset (Sites d L)} {μ : Sites d L → ℕ}
    {w : Sites d L → ℝ}
variable {v : Sites d L} {p q a c : ℕ}
variable [NeZero L]

theorem Walk.join (g : Walk x x A n p) (h : Walk y y B m q) :
    Walk x x (A ∪ B) (n+m+2) (p+q+2*jump (sep x y)) := by
  have a := g.step (le_refl (jump (sep x y)))
  have b := h.step (le_refl (jump (sep y x)))
  have t := a.append b
  rw [Loop.reverse y x] at t
  have e : insert y A ∪ insert x B = A ∪ B := by
    ext z
    simp only [mem_union,mem_insert]
    have f : z = y → z ∈ B := by rintro rfl;exact h.last
    have i : z = x → z ∈ A := by rintro rfl;exact g.last
    tauto
  rw [e,show n+1+(m+1)=n+m+2 by omega,
    show p+jump (sep x y)+(q+jump (sep x y))=p+q+2*jump (sep x y) by omega] at t
  exact t

def labor (b : ℕ) (μ : Sites d L → ℕ) (A : Finset (Sites d L)) :=
  528*((b+1)*A.card+mass μ A)

omit [NeZero L] in
theorem labor_add (b : ℕ) (μ : Sites d L → ℕ) (g : Disjoint A B) :
    labor b μ (A ∪ B) = labor b μ A+labor b μ B := by
  rw [labor,labor,labor,mass_join _ g,card_union_of_disjoint g];ring

theorem labor_leaf (b : ℕ) (μ : Sites d L → ℕ) (x : Sites d L) :
    4*rank b μ {x}+272 ≤ labor b μ {x} := by
  simp only [labor,mass,card_singleton,mul_one,sum_singleton]
  have := rank_single b μ x
  omega

end Trunk
end HH
