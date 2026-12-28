module

public import Holstein.TwoGroups

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


open EndTrace

theorem kernel_local :
    recovery = (Δ*J) • (1 : Op (Bool × Bool)) +
      (-(Δ*J)) • tensor zOp zOp +
      (2*J) • (tensor raising raisingᵀ + tensor raisingᵀ raising) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [recovery,tensor,zOp,raising,diagonal_apply,sign,unitM,Matrix.one_apply] <;> ring

variable {X : Type} [Fintype X] [DecidableEq X]


def exchange (X : Type) [Fintype X] [DecidableEq X] := tensor (up X) (up X)ᵀ
def netZ (X : Type) [Fintype X] [DecidableEq X] :=
  tensor (az X) 1 + tensor 1 (az X)
def pulled (X : Type) [Fintype X] [DecidableEq X] (h : ℝ) :=
  pull (join X) (completeCell X (size X * J * h))

theorem axial_join (X : Type) [Fintype X] [DecidableEq X] :
    pull (join X) (diagonal axial) = netZ X := by
  ext i j
  have z : axial (join X i) = totalZ i.1 + totalZ i.2 := by
    simp only [axial,Fintype.sum_prod_type,Fintype.sum_bool,join,Equiv.coe_fn_mk,
      Bool.false_eq_true,↓reduceIte,totalZ]; ring
  simp only [pull_app,diagonal_apply,(join X).injective.eq_iff,z]
  rcases i with ⟨i,j₁⟩
  rcases j with ⟨k,l⟩
  by_cases a : i=k <;> by_cases b : j₁=l <;>
    simp [a,b,netZ,tensor,az,diagonal_apply,Matrix.one_apply]

theorem bond_one (e : Edge X) : bond e (1 : Op (Bool × Bool)) = 1 :=
  (bond_law Bool e).one

theorem recover_sum (X : Type) [Fintype X] [DecidableEq X] :
    pull (join X) (∑ e, bond e recovery) =
    (size X ^ 2 * (Δ*J)) • (1 : Op (Double X)) +
    (-(Δ*J)) • tensor (az X) (az X) +
    (2*J) • (exchange X + (exchange X)ᵀ) := by
  simp only [kernel_local,bond_add,bond_smul,bond_one,sum_add_distrib,← Finset.smul_sum]
  have g (r : ℝ) (A : Op (Spins X)) : pull (join X) (r • A) = r • pull (join X) A := rfl
  have a (A B : Op (Spins X)) : pull (join X) (A+B) = pull (join X) A + pull (join X) B := rfl
  have o : ∑ _ : Edge X, (1 : Op (Spins X)) = (size X ^ 2) • (1 : Op (Spins X)) := by
    ext i j; simp [Matrix.sum_apply,size,Edge,sq]
  rw [a,a,g,o,g,pull_one,smul_smul,mul_comm (Δ*J),g,join_sum,z_sum,g,a,
    join_sum,join_sum,← lift_T]
  simp only [exchange,ten_T,transpose_transpose,up]

theorem energy (X : Type) [Fintype X] [DecidableEq X] (h : ℝ) :
    pulled X h = (-(size X ^ 2 * (Δ*J))) • (1 : Op (Double X)) +
      (Δ*J) • tensor (az X) (az X) +
      (- (2*J)) • (exchange X + (exchange X)ᵀ) -
      (size X * J * h) • netZ X := by
  simp only [pulled,completeCell,Flow.spin,one_pow,one_smul]
  change -pull (join X) (∑ e, bond e recovery) -
    (size X * J * h) • pull (join X) (diagonal axial) = _
  rw [recover_sum,axial_join]
  module

end Macro
end HH
