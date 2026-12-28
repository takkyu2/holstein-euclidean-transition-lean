module

public import Holstein.OscBare

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Osc

open Heat Flow Word Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}

theorem site_sub (x : Site X) (A B : Op (Ion K)) : loc x (A-B) = loc x A - loc x B := by
  ext i j
  simp only [loc,embed,Matrix.of_apply,Matrix.sub_apply]
  split <;> simp

theorem stagger_form (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    (vol X)⁻¹ • ∑ x : Site X, sign x.1 • loc x (diagonal (charge (K:=K))) =
      diagonal stagger := by
  ext i j
  simp only [loc_diag,Matrix.smul_apply,Matrix.sum_apply,diagonal_apply,smul_eq_mul]
  by_cases h : i = j
  · simp [h,Fintype.sum_prod_type,vol,stagger,sublattice,avg,sign]
    ring
  simp [h]

theorem physical (X : Type) [Fintype X] [DecidableEq X] (K : ℕ) :
    coordinate X K = (vol X)⁻¹ • ∑ x : Site X, sign x.1 • loc x (bareB K + (bareB K)ᵀ) := by
  simp only [coordinate,mode,side,Bool.false_eq_true,ite_false,ite_true,bareB,transpose_sub,
    diagonal_transpose,loc_add,site_sub,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib,
    stagger_form,two_smul]
  abel

end Osc
end HH
