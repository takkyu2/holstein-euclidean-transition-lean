module

public import Holstein.TimedLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Phase

open Matrix Heat Flow Word Macro Transport EndTrace Moment

variable {X : Type} [Fintype X] [DecidableEq X]

variable {c h : ℝ} {A B M : Op (Spins X)}
variable {k l : ℤ} {u R : ℝ}

def step (a : Bool) : ℤ := if a then 1 else -1
def axis (b a : Bool) : Letter := (b,a,!a)
def rotate (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Bool) :=
  R⁻¹ • (op X (axis false a) + op X (axis true a))
def band (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (k : ℤ) :=
  rotate X R (decide (0 < k)) ^ k.natAbs

theorem axis_grade (b a : Bool) : grade (axis b a) = step a := by
  cases a <;> simp [axis,grade,step]

omit [DecidableEq X] in
theorem plus (a : Shifts A k) (b : Shifts B k) : Shifts (A+B) k := by
  intro i j z
  by_cases e : A i j = 0
  · rw [Matrix.add_apply,e,zero_add] at z;exact b _ _ z
  exact a _ _ e

omit [DecidableEq X] in
theorem scale (u : ℝ) (a : Shifts A k) : Shifts (u • A) k := by
  intro i j z
  rw [Matrix.smul_apply,smul_eq_mul] at z
  exact a _ _ (right_ne_zero_of_mul z)

theorem unit_shift (X : Type) [Fintype X] [DecidableEq X] :
    Shifts (1:Op (Spins X)) 0 := eval_shift X []

theorem power (a : Shifts A k) (n : ℕ) : Shifts (A^n) (n*k) := by
  induction n with
  | zero => simpa using unit_shift X
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul a

theorem rotate_shift (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (a : Bool) :
    Shifts (rotate X R a) (step a) := by
  have q (b : Bool) := op_shift X (axis b a)
  simp only [axis_grade] at q
  exact scale _ (plus (q false) (q true))

theorem band_degree (k : ℤ) : (k.natAbs:ℤ) * step (decide (0 < k)) = k := by
  simp only [step,decide_eq_true_eq]
  split <;> simp only [mul_one,mul_neg_one] <;> omega

theorem band_shift (X : Type) [Fintype X] [DecidableEq X] (R : ℝ) (k : ℤ) :
    Shifts (band X R k) k := by
  simpa only [band,band_degree] using
    power (rotate_shift X R (decide (0 < k))) k.natAbs

theorem total_size (w : Text) : (Moment.total w).natAbs ≤ w.length := by
  induction w with
  | nil => simp [Moment.total]
  | cons a w ih =>
    rw [total_cons,List.length_cons]
    have := small_grade a
    omega

theorem evolve_shift (X : Type) [Fintype X] [DecidableEq X] (h u : ℝ) (q : Visits) :
    Shifts (evolve (cell X h) u (agenda X q)) (Moment.total (bareList q)) := by
  induction q with
  | nil => exact unit_shift X
  | cons x q ih =>
    have d := ((heat_neutral X h (u*x.1)).mul (op_shift X x.2)).mul ih
    rw [zero_add] at d
    rw [bareList,List.map_cons,total_cons];exact d

theorem trace_vanish (e : Shifts M k) (d : k ≠ 0) : trace M = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_contra v
  have g := e i i v
  simp [d] at g

theorem chrono_zero (c h : ℝ) (q : Visits) (e : Shifts M k)
    (d : k ≠ -Moment.total (bareList q)) : chrono c h M q = 0 := by
  have i := ((heat_neutral X h (spinBeta X c * rest q)).mul e).mul
    (evolve_shift X h (spinBeta X c) q)
  rw [chrono,trace_vanish i (by omega),zero_div]

end Phase
end HH
