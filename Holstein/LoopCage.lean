module

public import Holstein.LoopCut

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}
variable {u v : Fin d → Sites d L → M} {q : Fin d → Fin d → Sites d L → M}

def cage (a : Sites d L) (b : ℕ) (x : Sites d L) := ∀ i : Fin d, L ≤ pos a i x + b

def confined (a : Sites d L) (b : ℕ) (f : Sites d L → M) :=
  ∀ x, ¬cage a b x → f x = 0

theorem pos_else (a x : Sites d L) (n : ℕ) (e : i ≠ j) :
    pos a j (atLine a i x n) = pos a j x := by
  simp [pos,atLine,e.symm]

theorem cage_line (u : cage a r (atLine a i x R)) (h : L ≤ pos a i x + r) :
    cage a r x := by
  intro j
  by_cases y : i = j
  · rwa [← y]
  have t := u j
  rwa [pos_else _ _ _ y] at t

theorem confined.H (s : confined a r f) (i : Fin d) : confined a r (Loop.H a i f) := by
  intro x t
  unfold Loop.H
  rw [neg_eq_zero]
  refine sum_eq_zero fun n h => s _ (fun e => t (cage_line e ?_))
  have z := e i
  have j := mem_range.mp h
  rw [pos_line _ _ _ (j.trans (pos_small ..))] at z
  omega

theorem confined.P (s : confined a r f) (h : 1 ≤ r) (i : Fin d) :
    confined a r (Loop.P a i f) := by
  intro x t
  unfold Loop.P
  split
  · next w => exact sum_eq_zero fun n _ => s _ (fun e => t (cage_line e (by omega)))
  rfl

theorem confined.E (s : confined a r f) (h : r < L) (i : Fin d) :
    Loop.E a i f = 0 := by
  funext x
  refine s _ (fun t => ?_)
  have z := t i
  rw [pos_line _ _ _ (by omega)] at z
  omega

end Loop
end HH
