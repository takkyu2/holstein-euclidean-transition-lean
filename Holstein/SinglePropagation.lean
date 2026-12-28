module

public import Holstein.ShiftedTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
    {E : I → ℝ} {A B P Q : COp I} {z : ℂ} {u t : ℝ}

abbrev Interval (I : Type) := ℝ × Bool × COp I

def select (d : I → Bool) (b : Bool) : COp I :=
  diagonal (fun i => if d i = b then 1 else 0)

def localOp (d : I → Bool) (x : Interval I) := select d x.2.1 * x.2.2
def slot (d : I → Bool) (x : Interval I) : ℝ × COp I := (x.1,localOp d x)
def paid (x : Interval I) : ℝ := if x.2.1 then x.1 else 0
def rebate (s : ℝ) : ℂ := exp (-s/8)
def bill (q : List (Interval I)) := (q.map paid).sum

theorem cutoff (d : I → Bool) (b : Bool) : UnitBound (select d b) := by
  apply diag_unit
  intro i
  split <;> simp

theorem accepted {x : Interval I} (d : I → Bool) (a : UnitBound x.2.2) :
    UnitBound (localOp d x) := (cutoff d x.2.1).mul a

theorem rebate_sum (s t : ℝ) : rebate (s+t) = rebate s * rebate t := by
  rw [rebate,rebate,rebate,neg_add,add_div,Real.exp_add,Complex.ofReal_mul]

theorem shifted_slot (E : I → ℝ) (d : I → Bool) (x : Interval I) :
    ray E x.1 * localOp d x =
      rebate (paid x) • (ray (reduced d E) x.1 * localOp d x) := by
  rw [localOp,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.smul_mul]
  congr 1
  ext i j
  rw [ray,ray,Matrix.smul_apply,smul_eq_mul,diagonal_mul,diagonal_mul,select]
  by_cases e : i = j
  · subst j
    rw [diagonal_apply_eq]
    split
    next h =>
      simp only [mul_one,reduced,h,rebate,paid,Complex.ofReal_exp,← Complex.exp_add]
      congr 1
      split <;> push_cast <;> ring
    next => simp
  · rw [diagonal_apply_ne _ e]
    simp

theorem shift_list (E : I → ℝ) (d : I → Bool) (q : List (Interval I)) :
    product E (q.map (slot d)) =
      rebate (bill q) • product (reduced d E) (q.map (slot d)) := by
  induction q with
  | nil => simp [product,bill,rebate]
  | cons x q ih =>
    have a (E : I → ℝ) :
        product E ((x::q).map (slot d)) = ray E x.1 * localOp d x * product E (q.map (slot d)) :=
      by simp [product,slot]
    rw [a E,a (reduced d E),shifted_slot,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [show bill (x::q) = paid x + bill q by simp [bill],rebate_sum]

end Word
end HH
