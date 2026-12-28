module

public import Holstein.PrismRectangle

@[expose] public section
noncomputable section

namespace HH
namespace Prism
open scoped Classical

variable {E : Type} {F : (E → ℝ) → ℝ} {δ h : ℝ} {u v : E → ℝ}

variable (P : Fin 3 → E → Prop)

def block (i : E) : Fin 3 := if P 0 i then 0 else if P 1 i then 1 else 2

def piece (y : E → ℝ) (k : Fin 3) (i : E) := if block P i = k then y i else 0

theorem parts (y : E → ℝ) :
    y = piece P y 0 + piece P y 1 + piece P y 2 := by
  funext i
  simp only [Pi.add_apply,piece]
  generalize block P i = a
  fin_cases a <;> simp

theorem part_le (a : 0 ≤ h) (q : ∀ i, |u i| ≤ h) (k : Fin 3) (i : E) :
    |piece P u k i| ≤ h := by
  unfold piece
  split
  · exact q i
  simpa using a

theorem part_zero (sep : ∀ s t, s ≠ t → ∀ i, P s i → ¬P t i)
    (y : E → ℝ) {k s : Fin 3} (a : s ≠ k) (i : E) (r : P s i) :
    piece P y k i = 0 := by
  have cand : block P i = s := by
    unfold block
    split
    · next j => exact Classical.byContradiction fun n => sep _ _ n i j r
    · next j =>
      split
      · next b => exact Classical.byContradiction fun n => sep _ _ n i b r
      · next b =>
        have f : s ≠ 0 := fun z => j (z ▸ r)
        have g : s ≠ 1 := fun z => b (z ▸ r)
        fin_cases s <;> simp_all
  simp [piece,cand,a]

def freeze (S : E → Prop) (x y : E → ℝ) (i : E) := if S i then x i else y i

theorem freeze_self (S : E → Prop) (x : E → ℝ) : freeze S x x = x := by
  ext
  simp [freeze]

theorem freeze_add (S : E → Prop) (x : E → ℝ) (q : ∀ i, S i → u i = 0) (y : E → ℝ) :
    freeze S x (y+u) = freeze S x y + u := by
  ext i
  simp only [freeze,Pi.add_apply]
  split
  · next h => simp [q _ h]
  rfl

theorem omit_pair (i j : Fin 3) : ∃ s : Fin 3, s ≠ i ∧ s ≠ j :=
  (by decide : ∀ a b : Fin 3, ∃ s : Fin 3, s ≠ a ∧ s ≠ b) i j

end Prism
end HH
