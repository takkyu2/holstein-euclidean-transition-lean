module

public import Holstein.Masks

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

def Shifts (M : Op (Spins X)) (q : ℤ) := ∀ i j, M i j ≠ 0 → axial i - axial j = 2*q

theorem Shifts.mul {m n : ℤ} (a : Shifts A m) (b : Shifts B n) : Shifts (A*B) (m+n) := by
  intro i j w
  rw [Matrix.mul_apply] at w
  obtain ⟨k,_,e⟩ := exists_ne_zero_of_sum_ne_zero w
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp e
  push_cast
  linarith [a i k p,b k j q]

omit [DecidableEq X] in
theorem diag_shift (f : Spins X → ℝ) : Shifts (diagonal f) 0 := by
  intro i j h
  by_cases q : i=j
  · simp [q]
  simp [q] at h

theorem single_shift (a : Letter) (x : X) :
    Shifts (loc (a.1,x) (unitM a.2.1 a.2.2)) (grade a) := by
  intro i j e
  simp only [loc,embed,of_apply,unitM] at e
  split at e
  · rename_i t
    split at e
    · rename_i r
      rw [axial,axial,← sum_sub_distrib,sum_eq_single (a.1,x)]
      · rw [r.1,r.2]
        rcases a with ⟨b,d,f⟩
        cases d <;> cases f <;> norm_num [grade,sign]
      · intro y _ h
        have p := congrFun t y
        rw [Function.update_of_ne h] at p
        rw [p,sub_self]
      · simp
    exact (e rfl).elim
  exact (e rfl).elim

theorem op_shift (X : Type) [Fintype X] [DecidableEq X] (a : Letter) :
    Shifts (op X a) (grade a) := by
  intro i j e
  rw [op,group,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply] at e
  obtain ⟨x,_,g⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul e)
  exact single_shift a x i j g

theorem eval_shift (X : Type) [Fintype X] [DecidableEq X] (p : Text) :
    Shifts (eval X p) (total p) := by
  induction p with
  | nil =>
    change Shifts (1:Op (Spins X)) 0
    rw [← diagonal_one]
    exact diag_shift _
  | cons a p ih =>
    rw [eval_cons,total_cons]
    exact (op_shift _ _).mul ih

omit [DecidableEq X] in
theorem axial_num (i : Double X) : axial (Macro.join X i) = Macro.num i := by
  simp only [axial,Fintype.sum_prod_type,Fintype.sum_bool,Macro.join,Equiv.coe_fn_mk,
    Bool.false_eq_true,↓reduceIte,Macro.num,totalZ];ring

theorem heat_neutral (X : Type) [Fintype X] [DecidableEq X] (h b : ℝ) :
    Shifts (kernel (cell X h) b) 0 := by
  intro i j q
  obtain ⟨i,rfl⟩ := (Macro.join X).surjective i
  obtain ⟨j,rfl⟩ := (Macro.join X).surjective j
  rw [axial_num,axial_num,Int.cast_zero,mul_zero]
  apply sub_eq_zero.mpr
  by_contra t
  apply q
  rw [← pull_app (Macro.join X) (kernel (cell X h) b),pull_kernel _ (show
    (cell X h)ᵀ = cell X h from spin_sym ..)]
  exact kernel_block (pulled_T X h) (same_num h) _ _ _ t

theorem read_vanish (c h : ℝ) {n : ℤ} (t : n ≠ 0) (q : Shifts M n) :
    reading X c h M = 0 := by
  have r := (heat_neutral X h (spinBeta X c)).mul q
  rw [zero_add] at r
  have f : trace (kernel (cell X h) (spinBeta X c) * M) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_contra v
    have g := r i i v
    simp [t] at g
  exact (congrArg (· / Macro.part (cell X h) (spinBeta X c)) f).trans (zero_div _)

end Moment
end HH
