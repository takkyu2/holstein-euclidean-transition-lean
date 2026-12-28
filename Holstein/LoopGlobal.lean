module

public import Holstein.LoopSpine
public import Holstein.LoopLocal

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

theorem clears (a : Sites d L) (l : List (Fin d)) (u : Chain d L M)
    (h : ∀ i j, i ≠ j → i ∉ l → D i (u j) = 0) : leftOver a l (C u) = 0 := by
  induction l generalizing u with
  | nil =>
    rw [leftOver]
    funext i j
    by_cases e : i = j
    · subst j; exact (C_closed _).zero _
    rw [C,h _ _ e (by simp),h _ _ (Ne.symm e) (by simp),sub_zero]
    rfl
  | cons k l ih =>
    rw [leftOver,collapse]
    refine ih _ fun i j p q => off_spine _ _ _ p ?_
    by_cases g : k=i
    · exact Or.inl g
    exact Or.inr (h i j p (by simp [Ne.symm g,q]))

def large (q : Tile d L M) := spanOut 0 univ.toList q

theorem large_exact (u : Chain d L M) : C (large (C u)) = C u := by
  have h := clears (0 : Sites d L) univ.toList u (by simp)
  rw [balance] at h
  exact (sub_eq_zero.mp h).symm

theorem order_all (i : Fin d) : i ∈ order d := by
  unfold order
  split
  · next w => subst d;fin_cases i <;> decide
  simp

theorem piece_global (z : Sites d L) (r : ℕ) (u : Chain d L M) :
    C (piece z r (C u)) = C u := by
  have t := clears (upper z r) (order d) u (fun i _ _ h => False.elim (h (order_all _)))
  rw [balance] at t
  exact (sub_eq_zero.mp t).symm

end Loop
end HH
