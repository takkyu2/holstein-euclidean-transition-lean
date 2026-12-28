module

public import Holstein.SewOrdinary

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Join

open Word Matrix Heat Flow Macro Phase Port Bundle Transition Relay Sew

variable {I J : Type}


variable {E : Type}

theorem sum_left (s : Finset E) (F : E → Op I) (B : Op J) :
    tensor (∑ e ∈ s, F e) B = ∑ e ∈ s, tensor (F e) B := by
  ext i j;simp only [tensor,of_apply,Matrix.sum_apply,Finset.sum_mul]

theorem sum_right (s : Finset E) (F : E → Op J) (A : Op I) :
    tensor A (∑ e ∈ s, F e) = ∑ e ∈ s, tensor A (F e) := by
  ext i j;simp only [tensor,of_apply,Matrix.sum_apply,Finset.mul_sum]

theorem add_left (A B : Op I) (C : Op J) :
    tensor (A+B) C = tensor A C + tensor B C := by
  ext i j;simp [tensor,add_mul]

theorem add_right (A : Op I) (B C : Op J) :
    tensor A (B+C) = tensor A B + tensor A C := by
  ext i j;simp [tensor,mul_add]

theorem sub_left (A B : Op I) (C : Op J) :
    tensor (A-B) C = tensor A C - tensor B C := by
  ext i j;simp [tensor,sub_mul]

theorem sub_right (A : Op I) (B C : Op J) :
    tensor A (B-C) = tensor A B - tensor A C := by
  ext i j;simp [tensor,mul_sub]

theorem scale_left (a : ℝ) (A : Op I) (B : Op J) :
    tensor (a • A) B = a • tensor A B := by
  ext i j;simp [tensor,mul_assoc]

theorem scale_right (a : ℝ) (A : Op I) (B : Op J) :
    tensor A (a • B) = a • tensor A B := by
  ext i j;simp [tensor,mul_left_comm]

def apart [DecidableEq I] [DecidableEq J] (A : Op I) (B : Op J) :=
  tensor A (1:Op J) + tensor (1:Op I) B

end Join
end HH
