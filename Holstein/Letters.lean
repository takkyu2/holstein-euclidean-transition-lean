module

public import Holstein.Aligned

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Moment

open Matrix Heat Flow Word Macro Transport EndTrace

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}

abbrev Letter := Bool × Bool × Bool
abbrev Text := List Letter
def op (X : Type) [Fintype X] [DecidableEq X] (a : Letter) :=
  group X a.1 (unitM a.2.1 a.2.2)
def eval (X : Type) [Fintype X] [DecidableEq X] (p : Text) : Op (Spins X) :=
  (p.map (op X)).prod
def canon (a : Letter) : Letter := if a.2.1 = a.2.2 then a else (false,a.2)
def grade (a : Letter) : ℤ := (if a.2.1 then 1 else 0) - (if a.2.2 then 1 else 0)
def total (p : Text) := (p.map grade).sum
def symbol (a : Letter) (p : Point) :=
  let u := pick a.1 p
  if a.2.1 = a.2.2 then (1-sign a.2.1 * u.1)/2 else u.2/2
def mono (w : Text) (p : Point) := (w.map fun a => symbol a p).prod

theorem op_bound (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (a : Letter) :
    Bnd (op X a) 1 := group_bound _ _ (unitM_bound ..)

theorem eval_cons (X : Type) [Fintype X] [DecidableEq X] (a : Letter) (p : Text) :
    eval X (a::p) = op X a * eval X p := by simp [eval]
theorem eval_append (X : Type) [Fintype X] [DecidableEq X] (p q : Text) :
    eval X (p++q) = eval X p * eval X q := by simp [eval]

theorem eval_bound (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (p : Text) :
    Bnd (eval X p) 1 := by
  induction p with
  | nil => exact Bnd.one
  | cons a p ih =>
    rw [eval_cons]
    simpa only [mul_one] using (op_bound X a).mul ih

theorem br_local {x : X} (a b : Bool) (A B : Op Bool) :
    br (loc (a,x) A) (∑ y, loc (b,y) B) = br (loc (a,x) A) (loc (b,x) B) := by
  rw [br_sumR,sum_eq_single x]
  · intro y _ h
    exact sub_eq_zero.mpr (loc_comm (by simp [h.symm]) A B)
  · simp

theorem op_comm (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (a b : Letter) :
    Bnd (br (op X a) (op X b)) (2 / size X) := by
  simp only [op,group,br_smulL,br_smulR,br_sumL,br_local]
  refine ((Bnd.sum (s:=univ) (g:=fun _ : X => 2*1*1) (fun i _ =>
    br_bound ((unitM_bound _ _).loc' (a.1,i)) ((unitM_bound _ _).loc' (b.1,i)))).smul _ |>.smul
    _).mono ?_
  have n := size_pos X
  rw [sum_const,card_univ,nsmul_eq_mul,← size,abs_of_pos (inv_pos.mpr n)]
  apply le_of_eq; field_simp

theorem op_up (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    op X (b,true,false) = transverse X b true := rfl
theorem op_dn (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    op X (b,false,true) = transverse X b false := by
  simp [op,transverse,climb,raising,group_T,unitM_T]

theorem canon_right (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ)
    (a : Letter) {A : Op (Spins X)} (p : Bnd A 1) :
    |reading X c h (A * op X a) - reading X c h (A * op X (canon a))| ≤ skew X c h := by
  have k : 0 ≤ skew X c h := sqrt_nonneg _
  rcases a with ⟨b,i,j⟩
  by_cases d : i=j
  · simp [canon,d,k]
  cases b
  · simp [canon,d,k]
  rw [abs_sub_comm,← read_sub,← mul_sub]
  cases i <;> cases j <;> try contradiction
  · simp only [canon,Bool.false_eq_true,↓reduceIte,op_dn]
    exact skew_bound false _ _ p
  · simp only [canon,Bool.true_eq_false,↓reduceIte,op_up]
    exact skew_bound true _ _ p

end Moment
end HH
