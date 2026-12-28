module

public import Holstein.LoopPath

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Loop

open Period Z8
variable {d L r R : ℕ} [NeZero L] {a x y z : Sites d L} {i j k : Fin d}
variable {M : Type} [AddCommGroup M] {f g : Sites d L → M}

theorem D_H (a : Sites d L) (i : Fin d) (f : Sites d L → M) :
    D i (H a i f) = f - P a i f := by
  funext x
  simp only [D,H,pos_next,atLine_same,Pi.sub_apply,P]
  have t := pos_small a x i
  by_cases w : pos a i x + 1 = L
  · rw [ite_eq_left w,w,Nat.mod_self,sum_range_zero,sumLine,← congrArg range w,sum_range_succ,atLine_at]
    abel
  rw [ite_eq_right w,Nat.mod_eq_of_lt (by omega),sum_range_succ,atLine_at]
  abel

theorem H_D (a : Sites d L) (i : Fin d) (f : Sites d L → M) :
    H a i (D i f) = f - E a i f := by
  funext x
  simp only [H,D,← atLine_next,Pi.sub_apply,E]
  rw [sum_range_sub' (fun n => f (atLine a i x n)),atLine_at]
  abel

theorem D_H_comm (e : i ≠ j) (a : Sites d L) (f : Sites d L → M) :
    D j (H a i f) = H a i (D j f) := by
  funext x
  simp only [H,D,pos_other _ _ e,atLine_other _ _ _ e,sum_sub_distrib]
  abel

theorem D_comm (i j : Fin d) (f : Sites d L → M) :
    D i (D j f) = D j (D i f) := by
  funext x
  simp only [D,add_right_comm x (Period.shift i)]
  abel

theorem H_sub (a : Sites d L) (i : Fin d) (f g : Sites d L → M) :
    H a i (f-g) = H a i f - H a i g := by
  funext x
  simp only [H,Pi.sub_apply,sum_sub_distrib];abel

end Loop
end HH
