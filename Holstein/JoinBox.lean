module

public import Holstein.MarksIsometry
public import Holstein.LocalTest

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {I J : Type}


def box (A : COp I) (B : COp J) : COp (I × J) :=
  of fun i j => A i.1 j.1 * B i.2 j.2

theorem box_at (A : COp I) (B : COp J) (i j : I × J) :
    box A B i j = A i.1 j.1 * B i.2 j.2 := rfl

theorem box_mul [Fintype I] [Fintype J] (A C : COp I) (B D : COp J) :
    box A B * box C D = box (A*C) (B*D) := by
  ext i j
  simp only [box_at,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem box_id [DecidableEq I] [DecidableEq J] :
    box (1 : COp I) (1 : COp J) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases a : i=k <;> by_cases b : j=l <;> simp [box_at,Matrix.one_apply,a,b]

theorem box_trace [Fintype I] [Fintype J] (A : COp I) (B : COp J) :
    trace (box A B) = trace A * trace B := by
  simp only [trace,diag_apply,box_at,Fintype.sum_prod_type,Finset.sum_mul_sum]

theorem box_embed (A : Op I) (B : Op J) :
    complexify (tensor A B) = box (complexify A) (complexify B) := by
  ext i j;simp only [box_at,complexify,Matrix.map_apply,tensor,of_apply,Complex.ofReal_mul]

theorem box_left (A : COp I) (B : COp J) (r : ℝ) :
    box (r • A) B = r • box A B := by
  ext i j;simp only [box_at,Matrix.smul_apply,smul_mul_assoc]

theorem box_right (A : COp I) (B : COp J) (r : ℝ) :
    box A (r • B) = r • box A B := by
  ext i j;simp only [box_at,Matrix.smul_apply,mul_smul_comm]

end Join
end HH
