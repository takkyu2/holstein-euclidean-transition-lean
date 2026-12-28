module

public import Holstein.LoopHomotopy

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}

theorem sum_D (a : Sites d L) (i : Fin d) (f : Sites d L → M) :
    sumLine a i (D i f) = 0 := by
  funext x
  simp only [sumLine,D,← atLine_next]
  rw [sum_range_sub' (fun n => f (atLine a i x n)),atLine_end,sub_self]
  rfl

theorem sum_D_comm (e : i ≠ j) (a : Sites d L) (f : Sites d L → M) :
    D j (sumLine a i f) = sumLine a i (D j f) := by
  funext x
  simp only [sumLine,D,atLine_other _ _ _ e,sum_sub_distrib]

theorem rigid_line (w : D i f = 0) (a : Sites d L) : f = E a i f := by
  have p := H_D a i f
  rw [w,show H a i (0 : Sites d L → M) = 0 by funext y;simp [H]] at p
  exact sub_eq_zero.mp p.symm

theorem stand (w : ∀ i, D i f = 0) (x y : Sites d L) : f x = f y := by
  have p (s : Finset (Fin d)) (z : Sites d L) (h : ∀ i ∉ s, z i = y i) : f z = f y := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
      rw [show z = y from funext fun i => h _ (by simp)]
    | @insert i s _ ih =>
      refine (congrFun (rigid_line (w i) y) z).trans (ih (atLine y i z 0) ?_)
      intro j t
      by_cases e : j=i
      · subst j; simp [atLine]
      simp [atLine,e,h j (by simp [e,t])]
  exact p univ x (by simp)

end Loop
end HH
