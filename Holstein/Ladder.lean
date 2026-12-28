module

public import Holstein.Casimir

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def cartan (X : Type) [Fintype X] [DecidableEq X] := (cas_frame X).choose
def eig (i : GroupState X) := ev (cartan X i) (casimir X)
def ladder (X : Type) [Fintype X] [DecidableEq X] := rot (cartan X) (up X)
def rSq (i : GroupState X) := (eig i - (totalZ i)^2 - 2 * totalZ i) / 4
def lSq (i : GroupState X) := (eig i - (totalZ i)^2 + 2 * totalZ i) / 4

theorem frame_ortho (X : Type) [Fintype X] [DecidableEq X] : Ortho (cartan X) :=
  (cas_frame X).choose_spec.1.1

theorem diag_Z (X : Type) [Fintype X] [DecidableEq X] :
    rot (cartan X) (az X) = diagonal totalZ := by
  refine rot_of_eigen (frame_ortho X) _ fun i => ?_
  funext j
  rw [az,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  by_cases h : cartan X i j = 0
  · simp [h]
  rw [(cas_frame X).choose_spec.2 i j h]

theorem diag_C (X : Type) [Fintype X] [DecidableEq X] :
    rot (cartan X) (casimir X) = diagonal eig :=
  rot_of_eigen (frame_ortho X) _ (cas_frame X).choose_spec.1.2

theorem ladder_entry {i j : GroupState X} (h : ladder X i j ≠ 0) :
    eig i = eig j ∧ totalZ i = totalZ j + 2 := by
  have k := congrArg (rot (cartan X)) (cas_up X)
  rw [rot_br (frame_ortho X),diag_C,← ladder] at k
  have a := congrArg (fun M : Op (GroupState X) => M i j) k
  simp only [br_diag,show rot (cartan X) 0 = 0 by simp [rot],Matrix.zero_apply] at a
  have l := congrArg (rot (cartan X)) (z_plus X)
  rw [rot_br (frame_ortho X),diag_Z,rot_scale,← ladder] at l
  have b := congrArg (fun M : Op (GroupState X) => M i j) l
  simp only [br_diag,Matrix.smul_apply,smul_eq_mul] at b
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right h),
    by linarith [mul_right_cancel₀ h b]⟩

theorem ladder_norm (X : Type) [Fintype X] [DecidableEq X] :
    (ladder X)ᵀ * ladder X = diagonal rSq := by
  have k := diag_C X
  rw [casimir,rot_add,rot_add,rot_scale,rot_scale,rot_mul (frame_ortho X),
    rot_mul (frame_ortho X),diag_Z,rot_T,← ladder,diagonal_mul_diagonal] at k
  ext i j
  have a := congrArg (fun M : Op (GroupState X) => M i j) k
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,diagonal_apply] at a
  rw [diagonal_apply]
  by_cases h : i=j
  · subst j; simp only [↓reduceIte] at a ⊢; unfold rSq; linarith
  · simp only [h,↓reduceIte] at a ⊢; linarith

theorem ladder_norm_T (X : Type) [Fintype X] [DecidableEq X] :
    ladder X * (ladder X)ᵀ = diagonal lSq := by
  have k := congrArg (rot (cartan X)) (plus_minus X)
  rw [rot_br (frame_ortho X),diag_Z,rot_T,← ladder,br,ladder_norm] at k
  rw [sub_eq_iff_eq_add.mp k]
  ext i j
  by_cases h : i=j <;> simp [h,lSq,rSq]; ring

theorem sum_column (i : GroupState X) : ∑ j, (ladder X j i)^2 = rSq i := by
  rw [← diagonal_apply_eq rSq i,← ladder_norm]
  simp only [Matrix.mul_apply,transpose_apply,sq]

theorem sum_row (i : GroupState X) : ∑ j, (ladder X i j)^2 = lSq i := by
  rw [← diagonal_apply_eq lSq i,← ladder_norm_T]
  simp only [Matrix.mul_apply,transpose_apply,sq]

theorem r_nonneg (i : GroupState X) : 0 ≤ rSq i :=
  (sum_column i) ▸ sum_nonneg (fun _ _ => sq_nonneg _)

theorem l_nonneg (i : GroupState X) : 0 ≤ lSq i :=
  (sum_row i) ▸ sum_nonneg (fun _ _ => sq_nonneg _)

end Macro
end HH
