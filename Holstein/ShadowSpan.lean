module

public import Holstein.Shadow

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Wall.Model

open Phase

open scoped Classical
variable {V S : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
variable (M : Model V S) {A D : Finset V} {B E : Finset (V × V)} {i j : V} {e : V × V}

def Smooth (f : V → ℝ) := ∀ x t, t ∈ M.dirs → |f x - f (x+t)| ≤ 1

variable {f : V → ℝ}

omit [DecidableEq V] in
theorem end_smooth (a : M.Smooth f) (h : e ∈ M.links)
    (q : touches e i) (r : touches e j) : |f i - f j| ≤ 1 := by
  have g := a e.1 e.2 (mem_product.mp h).2
  rcases q with rfl|rfl <;> rcases r with rfl|rfl
  · simp
  · exact g
  · rw [abs_sub_comm];exact g
  simp

omit [DecidableEq V] in
theorem across_smooth (a : M.Smooth f) {w : V × V} (h : e ∈ M.links) (r : w ∈ M.links)
    (b : M.touch e w) : |f e.1 - f w.1| ≤ 3 := by
  obtain ⟨u,v,p,q,s⟩ := b
  have t : |f u-f v| ≤ 1 := by
    rcases s with rfl|⟨x,y,c,d⟩
    · simp
    · exact M.end_smooth a y c d
  have m := M.end_smooth a h (i:=e.1) (.inl rfl) p
  have n := M.end_smooth a r q (j:=w.1) (.inl rfl)
  linarith only [t,m,n,abs_sub_le (f e.1) (f u) (f w.1),abs_sub_le (f u) (f v) (f w.1)]

omit [Fintype V] [DecidableEq V] in
theorem many_smooth (a : M.Smooth f) {t : V} (h : t ∈ M.dirs) (i : V) (k : ℕ) :
    |f i - f (i+k • t)| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ]
    exact (abs_sub_le _ _ _).trans (add_le_add ih (a _ _ h))

end Wall.Model
end HH
