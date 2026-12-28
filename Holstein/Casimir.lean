module

public import Holstein.Collective

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def casimir (X : Type) [Fintype X] [DecidableEq X] :=
  az X * az X + (2:ℝ) • az X + (4:ℝ) • ((up X)ᵀ * up X)

theorem cas_alt (X : Type) [Fintype X] [DecidableEq X] :
    casimir X = az X * az X - (2:ℝ) • az X + (4:ℝ) • (up X * (up X)ᵀ) := by
  unfold casimir
  have h := plus_minus X
  unfold br at h
  rw [show up X * (up X)ᵀ = az X + (up X)ᵀ * up X from sub_eq_iff_eq_add.mp h]
  module

theorem cas_T (X : Type) [Fintype X] [DecidableEq X] : (casimir X)ᵀ = casimir X := by
  simp only [casimir,transpose_add,transpose_mul,transpose_smul,transpose_transpose,az,
    diagonal_transpose]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
theorem der (A B C : Op Y) : br (A*B) C = A * br B C + br A C * B := by
  simp only [br,mul_sub,sub_mul,Matrix.mul_assoc]; abel

omit [DecidableEq Y] in
theorem br_add (A B C : Op Y) : br (A+B) C = br A C + br B C := by
  simp only [br,mul_add,add_mul]; abel

theorem cas_up (X : Type) [Fintype X] [DecidableEq X] :
    br (casimir X) (up X) = 0 := by
  have h : br (up X)ᵀ (up X) = -az X := by
    rw [← plus_minus,br,br,neg_sub]
  have hz := z_plus X
  rw [casimir,br_add,br_add,br_smulL,br_smulL,der,der,h,hz,
    show br (up X) (up X) = 0 from sub_self _,mul_zero,zero_add,neg_mul,
    smul_mul_assoc,mul_smul_comm]
  have z := sub_eq_iff_eq_add.mp hz
  rw [z]; module

theorem cas_z (X : Type) [Fintype X] [DecidableEq X] :
    br (az X) (casimir X) = 0 := by
  have h : br (up X) (casimir X) = 0 :=
    sub_eq_zero.mpr (sub_eq_zero.mp (cas_up X)).symm
  have t : br (up X)ᵀ (casimir X) = 0 := by
    have k := congrArg Matrix.transpose (cas_up X)
    rw [br,transpose_sub,transpose_mul,transpose_mul,cas_T,transpose_zero] at k
    exact k
  rw [← plus_minus X,show br (up X) (up X)ᵀ = up X * (up X)ᵀ - (up X)ᵀ * up X from rfl,
    br_subL,der,der,h,t]
  simp

theorem cas_frame (X : Type) [Fintype X] [DecidableEq X] :
    ∃ U, Resolves (casimir X) U ∧ ∀ i j, U i j ≠ 0 → totalZ j = totalZ i := by
  apply simultaneous _ (cas_T X)
  intro i j h
  have k := congrArg (fun M : Op (GroupState X) => M i j) (cas_z X)
  simp only [az,br_diag,Matrix.zero_apply] at k
  exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr h)

def rot (U A : Op Y) := U * A * Uᵀ

omit [DecidableEq Y] in
theorem rot_T (U A : Op Y) : rot U Aᵀ = (rot U A)ᵀ := by
  simp only [rot,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem rot_mul {U : Op Y} (h : Ortho U) (A B : Op Y) :
    rot U (A*B) = rot U A * rot U B := by
  simp only [rot,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U,h.left,one_mul]

omit [DecidableEq Y] in
theorem rot_add (U A B : Op Y) : rot U (A+B) = rot U A + rot U B := by
  simp only [rot,mul_add,add_mul]

omit [DecidableEq Y] in
theorem rot_scale (U : Op Y) (c : ℝ) (A : Op Y) : rot U (c • A) = c • rot U A := by
  simp only [rot,mul_smul_comm,smul_mul_assoc]

theorem rot_br {U : Op Y} (h : Ortho U) (A B : Op Y) :
    rot U (br A B) = br (rot U A) (rot U B) := by
  rw [br,br,← rot_mul h,← rot_mul h]
  simp only [rot,mul_sub,sub_mul]

theorem rot_of_eigen {U A : Op Y} (h : Ortho U) (d : Y → ℝ)
    (e : ∀ i, A *ᵥ U i = d i • U i) : rot U A = diagonal d := by
  rw [rot,Matrix.mul_assoc]
  ext i j
  change U i ⬝ᵥ (A *ᵥ U j) = _
  rw [e,dotProduct_smul,h,smul_eq_mul,diagonal_apply]
  by_cases k : i = j <;> simp [k]

end Macro
end HH
