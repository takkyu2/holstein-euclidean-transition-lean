module

public import Holstein.LoopRegion
public import Holstein.LoopCycles

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

theorem front_line (w : front a r x) (i : Fin d) {n : ℕ} (h : n ≤ pos a i x) :
    front a r (atLine a i x n) := by
  intro j
  by_cases u : i = j
  · subst j;rw [pos_line _ _ _ (h.trans_lt (pos_small ..))];exact h.trans (w i)
  rw [pos_else _ _ _ u];exact w _

theorem front_H (w : front a r x) (i : Fin d) (q : ∀ y, front a r y → f y = 0) :
    H a i f x = 0 := by
  unfold H
  rw [neg_eq_zero]
  exact sum_eq_zero fun _ h => q _ (front_line w i (mem_range.mp h).le)

theorem front_reach (w : front a r x) (i : Fin d) (q : ∀ y, front a r y → f y = 0) :
    H a i (D i f) x = 0 := by
  rw [H_D,Pi.sub_apply,E,q x w,q _ (front_line w i (Nat.zero_le _)),sub_self]

theorem front_step (u : Chain d L M) (p : ∀ i j y, front a r y → C u i j y = 0)
    (b : r+1 < L) (w : front a r x) (i : Fin d) :
    D i (H a i (u i)) x = u i x ∧
    ∀ j, i ≠ j → (∀ y, front a r y → u j y = 0) → D j (H a i (u i)) x = 0 := by
  constructor
  · rw [D_H,Pi.sub_apply,P,ite_eq_right (by have := w i;omega),sub_zero]
  intro j h e
  have v := front_H (f:=C u i j) w i (p i j)
  rw [C,H_sub,Pi.sub_apply,front_reach w i e,sub_zero] at v
  rw [D_H_comm h];exact v

end Loop
end HH
