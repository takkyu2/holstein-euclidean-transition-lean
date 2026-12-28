module

public import Holstein.Kernel

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat Flow

variable {I : Type} [Fintype I] [DecidableEq I] {A U : Op I} {d : I → Bool}

def block (A : Op I) (d : I → Bool) (x : Interval I) :=
  complexify (kernel A x.1) * (select d x.2.1 * x.2.2)

def steps (A : Op I) (d : I → Bool) (q : List (Interval I)) := (q.map (block A d)).prod

def value (A : Op I) (d : I → Bool) (R : COp I) (q : List (Interval I)) :=
  trace (R * steps A d q)

theorem present_projection (u : Ortho U) (h : ∀ i j, U i j ≠ 0 → d i = d j) (b : Bool) :
    present U (select d b) = select d b := by
  have g : complexify U * select d b = select d b * complexify U := by
    ext i j
    rw [select,mul_diagonal,diagonal_mul]
    by_cases l : U i j = 0
    · simp [complexify,l]
    · rw [h i j l,mul_comm]
  rw [present,g,Matrix.mul_assoc,← cMul,u.right,cIdentity,mul_one]

theorem present_block (a : Aᵀ = A) (u : Resolves A U) (h : ∀ i j, U i j ≠ 0 → d i = d j)
    (x : Interval I) :
    present U (block A d x) =
      ray (levels A U) x.1 * localOp d (represented U x) := by
  rw [block,present_mul u.1,present_mul u.1,present_kernel a u,present_projection u.1 h]
  rfl

theorem present_steps (a : Aᵀ = A) (u : Resolves A U) (h : ∀ i j, U i j ≠ 0 → d i = d j)
    (q : List (Interval I)) :
    present U (steps A d q) =
      product (levels A U) ((q.map (represented U)).map (slot d)) := by
  induction q with
  | nil => simpa [steps,product] using present_id u.1
  | cons x q ih =>
    rw [show steps A d (x::q) = block A d x * steps A d q by simp [steps],
      present_mul u.1,present_block a u h,ih]
    simp only [product,List.map_cons,List.prod_cons,slot,represented]

theorem present_value (a : Aᵀ = A) (u : Resolves A U) (h : ∀ i j, U i j ≠ 0 → d i = d j)
    (R : COp I) (q : List (Interval I)) :
    value A d R q = ordered (levels A U) d (present U R) (q.map (represented U)) := by
  rw [value,← present_trace u.1,present_mul u.1,present_steps a u h,ordered]

end Word
end HH
