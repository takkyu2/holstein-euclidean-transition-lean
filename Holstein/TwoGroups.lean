module

public import Holstein.SpectralCS

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


variable {I K : Type}

def pull (e : I ≃ K) (A : Op K) := A.submatrix e e

@[simp] theorem pull_app (e : I ≃ K) (A : Op K) (i j : I) : pull e A i j = A (e i) (e j) :=
  rfl

theorem pull_one [DecidableEq I] [DecidableEq K] (e : I ≃ K) : pull e 1 = 1 := by
  ext i j; simp [Matrix.one_apply]

theorem pull_T (e : I ≃ K) (A : Op K) : pull e Aᵀ = (pull e A)ᵀ := rfl

theorem pull_mul [Fintype I] [Fintype K] (e : I ≃ K) (A B : Op K) :
    pull e (A * B) = pull e A * pull e B := by
  ext i j
  exact (Equiv.sum_comp e (fun k => A (e i) k * B k (e j))).symm

theorem ten_mul [Fintype I] [Fintype K] (A C : Op I) (B D : Op K) :
    tensor A B * tensor C D = tensor (A*C) (B*D) := by
  ext i j
  simp only [tensor,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ten_T (A : Op I) (B : Op K) : (tensor A B)ᵀ = tensor Aᵀ Bᵀ := rfl

theorem ten_diag [DecidableEq I] [DecidableEq K] (a : I → ℝ) (b : K → ℝ) :
    tensor (diagonal a) (diagonal b) = diagonal (fun i => a i.1 * b i.2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases u : i=k <;> by_cases v : j=l <;>
    simp [tensor,diagonal_apply,Prod.mk.injEq,u,v]

theorem ten_one [DecidableEq I] [DecidableEq K] :
    tensor (1 : Op I) (1 : Op K) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases u : i=k <;> by_cases v : j=l <;> simp [tensor,Matrix.one_apply,u,v]

theorem ten_ortho [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {A : Op I} {B : Op K} (a : Ortho A) (b : Ortho B) : Ortho (tensor A B) := by
  have h : tensor A B * (tensor A B)ᵀ = 1 := by rw [ten_T,ten_mul,a.right,b.right,ten_one]
  intro i j
  change (tensor A B * (tensor A B)ᵀ) i j = _
  rw [h,Matrix.one_apply]

theorem rot_ten [Fintype I] [Fintype K] (U A : Op I) (V B : Op K) :
    rot (tensor U V) (tensor A B) = tensor (rot U A) (rot V B) := by
  rw [rot,ten_T,ten_mul,ten_mul]; rfl

abbrev Double (X : Type) := GroupState X × GroupState X

def join (X : Type) : Double X ≃ Spins X where
  toFun i := fun y => if y.1 then i.2 y.2 else i.1 y.2
  invFun s := (fun x => s (false,x),fun x => s (true,x))
  left_inv _ := rfl
  right_inv _ := by funext ⟨b,x⟩;cases b <;> rfl

variable {X : Type} [Fintype X] [DecidableEq X]


omit [Fintype X] in
theorem join_put (i j : Double X) (e : Edge X) :
    put e (join X i) (view e (join X j)) =
      join X (Function.update i.1 e.1 (j.1 e.1),Function.update i.2 e.2 (j.2 e.2)) := by
  funext ⟨b,x⟩
  cases b
  · by_cases h : x = e.1 <;> simp [put,left,right,view,join,h]
  · by_cases h : x = e.2 <;> simp [put,left,right,view,join,Function.update_apply,h]

theorem join_tensor (e : Edge X) (A B : Op Bool) :
    pull (join X) (bond e (tensor A B)) = tensor (piece e.1 A) (piece e.2 B) := by
  ext i j
  simp only [pull_app,bond,embed,of_apply,join_put,(join X).injective.eq_iff,tensor,piece,
    Prod.ext_iff]
  split_ifs <;> simp_all [view,join,left,right]

theorem join_sum (X : Type) [Fintype X] [DecidableEq X] (A B : Op Bool) :
    pull (join X) (∑ e, bond e (tensor A B)) = tensor (liftSum X A) (liftSum X B) := by
  ext i j
  rw [pull_app,Matrix.sum_apply]
  simp only [← pull_app (join X) (bond _ _),join_tensor,Fintype.sum_prod_type]
  simp only [tensor,liftSum,of_apply,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]

end Macro
end HH
