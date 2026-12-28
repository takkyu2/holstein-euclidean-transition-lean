module

public import Holstein.ChargeShift

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Macro

open Matrix Heat Flow


open Word
variable {X : Type} [Fintype X] [DecidableEq X]


def num (i : Double X) := totalZ i.1 + totalZ i.2

theorem up_charge {i j : GroupState X} (g : up X i j ≠ 0) :
    totalZ i = totalZ j + 2 := by
  have l := congrArg (fun M : Op (GroupState X) => M i j) (z_plus X)
  simp only [az,br_diag,Matrix.smul_apply,smul_eq_mul] at l
  linarith [mul_right_cancel₀ g l]

theorem step_zero {i j : Double X} (q : num i ≠ num j) : exchange X i j = 0 := by
  simp only [exchange,tensor,of_apply,transpose_apply]
  by_contra h
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  apply q
  rw [num,num,up_charge a,up_charge b];ring

theorem same_num (h : ℝ) (i j : Double X) (q : num i ≠ num j) : pulled X h i j = 0 := by
  have p : i ≠ j := fun r => q (congrArg num r)
  rw [energy,netZ_diag,az,ten_diag]
  simp [p,step_zero q,step_zero q.symm]

theorem h_change (X : Type) [Fintype X] [DecidableEq X] (k h : ℝ) :
    pulled X h = pulled X k - (size X * J * (h-k)) • diagonal num := by
  rw [energy,energy,netZ_diag]
  unfold num
  module

theorem basis_z {i j : Double X} (u : basis X i j ≠ 0) :
    totalZ j.1 = totalZ i.1 ∧ totalZ j.2 = totalZ i.2 := by
  simp only [basis,tensor,of_apply] at u
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp u
  exact ⟨(cas_frame X).choose_spec.2 _ _ l,(cas_frame X).choose_spec.2 _ _ r⟩

theorem change_exact (X : Type) [Fintype X] [DecidableEq X] (c k h : ℝ) :
    kernel (pulled X h) (spinBeta X c) =
      diagonal (fun i => exp (spinBeta X c * (size X * J * (h-k)) * num i)) *
      kernel (pulled X k) (spinBeta X c) := by
  rw [h_change X k h,kernel_field (pulled_T X k) (same_num k)]

theorem grand (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (c k h : ℝ) :
    kernel (pulled X h) (spinBeta X c) =
      diagonal (fun i => exp (c*(h-k)*num i)) * kernel (pulled X k) (spinBeta X c) := by
  rw [change_exact X c k h,show spinBeta X c * (size X * J * (h-k)) = c*(h-k) by
    rw [spinBeta,← mul_assoc,div_mul_cancel₀ _ (mul_pos (size_pos X) J_pos).ne']]

def raw (c h : ℝ) (i : Double X) :=
  rot (basis X) (kernel (pulled X h) (spinBeta X c)) i i

theorem raw_shift [Nonempty X] (c k h : ℝ) (i : Double X) :
    raw c h i = exp (c * (h-k) * num i) * raw c k i := by
  have g : basis X * diagonal (fun i => exp (c*(h-k)*num i)) =
      diagonal (fun i => exp (c*(h-k)*num i)) * basis X := by
    apply commute_charge
    intro i j u
    obtain ⟨l,r⟩ := basis_z u
    rw [num,num,l,r]
  rw [raw,raw,grand X c k h,rot,← Matrix.mul_assoc,g,Matrix.mul_assoc,
    Matrix.mul_assoc,diagonal_mul,rot,Matrix.mul_assoc]

theorem as_part (X : Type) [Fintype X] [DecidableEq X] (c h : ℝ) :
    ∑ i : Double X, raw c h i = part (pulled X h) (spinBeta X c) := by
  change trace (rot (basis X) (kernel (pulled X h) (spinBeta X c))) = _
  rw [rot,trace_mul_cycle,(basis_ortho X).left,one_mul,kernel_trace (pulled_T ..)]

theorem sample_ratio (c h : ℝ) (i : Double X) :
    sample c h i = raw c h i / ∑ j : Double X, raw c h j := by
  rw [as_part,sample_exact,raw]

theorem raw_cont [Nonempty X] (c : ℝ) (i : Double X) :
    Continuous (fun h => raw c h i) := by
  have q : (fun h => raw c h i) = fun h => exp (c*(h-0)*num i) * raw c 0 i :=
    funext fun _ => raw_shift ..
  rw [q]
  fun_prop

theorem sample_cont [Nonempty X] (c : ℝ) (i : Double X) :
    Continuous (fun h => sample c h i) := by
  simp_rw [sample_ratio]
  have k : Continuous (fun h => ∑ j : Double X, raw c h j) :=
    continuous_finsetSum _ (fun j _ => raw_cont c j)
  exact (raw_cont c i).div k (fun h => by rw [as_part]; exact (part_pos ..).ne')

end Macro
end HH
