module

public import Holstein.CellEnergy

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow

variable {X : Type} [Fintype X] [DecidableEq X]


def basis (X : Type) [Fintype X] [DecidableEq X] := tensor (cartan X) (cartan X)
def bridge (X : Type) [Fintype X] [DecidableEq X] := tensor (ladder X) (ladder X)ᵀ
def energyZ (h : ℝ) (i : Double X) :=
  -(size X ^ 2 * (Δ*J)) + Δ*J* (totalZ i.1 * totalZ i.2) -
    (size X * J * h) * (totalZ i.1 + totalZ i.2)

theorem basis_ortho (X : Type) [Fintype X] [DecidableEq X] : Ortho (basis X) :=
  ten_ortho (frame_ortho X) (frame_ortho X)

theorem bridge_gram (X : Type) [Fintype X] [DecidableEq X] :
    (bridge X)ᵀ * bridge X = diagonal (fun i => rSq i.1 * lSq i.2) := by
  rw [bridge,ten_T,ten_mul,transpose_transpose,ladder_norm,ladder_norm_T,ten_diag]

theorem bridge_gram_T (X : Type) [Fintype X] [DecidableEq X] :
    bridge X * (bridge X)ᵀ = diagonal (fun i => lSq i.1 * rSq i.2) := by
  rw [bridge,ten_T,ten_mul,transpose_transpose,ladder_norm,ladder_norm_T,ten_diag]

theorem rot_one {I : Type} [Fintype I] [DecidableEq I] {U : Op I}
    (h : Ortho U) : rot U 1 = 1 := by rw [rot,mul_one,h.right]

theorem rot_sub {I : Type} [Fintype I] (U A B : Op I) :
    rot U (A-B) = rot U A - rot U B := by simp only [rot,mul_sub,sub_mul]

theorem netZ_diag (X : Type) [Fintype X] [DecidableEq X] :
    netZ X = diagonal (fun i => totalZ i.1 + totalZ i.2) := by
  rw [← axial_join]
  ext i j
  simp only [pull_app,diagonal_apply,(join X).injective.eq_iff]
  congr 1
  simp only [axial,Fintype.sum_prod_type,Fintype.sum_bool,join,Equiv.coe_fn_mk,
    Bool.false_eq_true,↓reduceIte,totalZ]; ring

theorem rot_total (X : Type) [Fintype X] [DecidableEq X] :
    rot (basis X) (netZ X) = netZ X := by
  rw [netZ,rot_add,basis,rot_ten,rot_ten,diag_Z,rot_one (frame_ortho X)]
  rfl

theorem rot_exchange (X : Type) [Fintype X] [DecidableEq X] :
    rot (basis X) (exchange X) = bridge X := by
  rw [exchange,basis,rot_ten,rot_T];rfl

theorem rot_zz (X : Type) [Fintype X] [DecidableEq X] :
    rot (basis X) (tensor (az X) (az X)) =
      diagonal (fun i => totalZ i.1 * totalZ i.2) := by
  rw [basis,rot_ten,diag_Z,ten_diag]

theorem rotated (X : Type) [Fintype X] [DecidableEq X] (h : ℝ) :
    rot (basis X) (pulled X h) = diagonal (energyZ h) -
      (2*J) • (bridge X + (bridge X)ᵀ) := by
  simp only [energy,rot_sub,rot_add,rot_scale,rot_T,rot_one (basis_ortho X),
    rot_exchange,rot_zz,rot_total]
  rw [netZ_diag]
  ext i j
  by_cases k : i=j <;> simp [k,energyZ] <;> ring

theorem ev_rot {I : Type} [Fintype I] [DecidableEq I] {U : Op I}
    (h : Ortho U) (x : Vec I) (A : Op I) : ev x A = ev (U *ᵥ x) (rot U A) := by
  have g : Uᵀ *ᵥ (U *ᵥ x) = x := by rw [mulVec_mulVec,h.left,one_mulVec]
  rw [rot,ev,ev,← mulVec_mulVec,← mulVec_mulVec,g]
  exact (h.dot _ _).symm

theorem ev_exact (x : Vec (Double X)) (h : ℝ) :
    ev x (pulled X h) =
    (∑ i, energyZ h i * ((basis X *ᵥ x) i)^2) -
      4 * J * ev (basis X *ᵥ x) (bridge X) := by
  rw [ev_rot (basis_ortho X),rotated,ev_sub,ev_diag,ev_smul,ev_add,ev_T]; ring

end Macro
end HH
