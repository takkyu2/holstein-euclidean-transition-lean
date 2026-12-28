module

public import Holstein.TransferCore

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Transition

open Word Matrix Heat Flow EndTrace Bridge Schur

variable {W E : Type} [DecidableEq W] {K : ℕ}


theorem single_sum (b s u t : Bool) (f : Ion K → ℝ) :
    ∑ z : Ion K, forwardLeg K b s u z (vac t) * f z =
      if t=s then ∑ j : Ph K, multiplier b s u * shift s 0 j * f ((true,u),j) else 0 := by
  rw [Fintype.sum_prod_type,sum_comm]
  by_cases h : t=s <;> simp [forward_entry,h,Label]

theorem both_sum (b d s u r v a c : Bool) (f : Duo K → ℝ) :
    ∑ z : Duo K, tensor (forwardLeg K b s u) (forwardLeg K d r v) z (vac a,vac c) * f z =
      if a=s ∧ c=r then ∑ i : Ph K, ∑ j : Ph K,
        multiplier b s u * multiplier d r v * shift s 0 i * shift r 0 j *
          f (((true,u),i),((true,v),j)) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [tensor,of_apply,mul_assoc,
    ← Finset.mul_sum,single_sum]
  split_ifs <;> simp_all [Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

omit [DecidableEq W] in
theorem signs_pair (e : Link W) (l s u : Bool) :
    multiplier (handX e.normal l) s u *
      multiplier (handY e.normal l) (chip e.normal s) (chip e.normal u) = signAt e u := by
  cases n : e.normal <;> cases l <;> cases s <;> simp [multiplier,handX,handY,chip,signAt,n]

omit [DecidableEq W] in
theorem core_column (e : Link W) (l : Bool) (s : Low W) (f : Duo K → ℝ) :
    e.scale * ∑ z, core K e.normal l z (vac (s e.x),vac (s e.y)) * f z =
      ∑ p : Exc K, amplitude e s p * f (first K p,second K e p) := by
  simp only [core_split,Matrix.sum_apply,Finset.sum_mul]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    enter [2,r]
    rw [sum_comm]
  simp only [both_sum,signs_pair,ite_and]
  by_cases j : active e s
  · have h := j
    unfold active at h
    simp [Fintype.sum_prod_type,amplitude,j,first,second,h,mul_add,Finset.mul_sum,mul_assoc]
  have h := j
  unfold active at h
  simp [amplitude,j,h]

end Transition
end HH
