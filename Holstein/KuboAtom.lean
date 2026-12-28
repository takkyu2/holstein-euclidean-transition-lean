module

public import Holstein.KuboLadder

@[expose] public section
noncomputable section

open Finset Filter Topology Real MeasureTheory
namespace HH
namespace Kubo

open Heat Flow Matrix Word
variable {X : Type} [Fintype X] [DecidableEq X] {K L : ℕ}
    {w : Edge X → ℝ} {D t β μ : ℝ} {U : Op (Basis X K)}
    {A B : Op (Ion K)} {x y : Site X} {e : Edge X} {b : Bool}

open Osc (ladder)

def sitePair (b : Bool) (K : ℕ) : Op (Ion K) :=
  if b then pairOp K else (pairOp K)ᵀ

theorem site_T (b : Bool) (K : ℕ) : (sitePair b K)ᵀ = sitePair (!b) K := by
  cases b <;> simp [sitePair]

theorem site_entry (b : Bool) (i j : Ion K) :
    sitePair b K i j = if i.1 = (false,!b) ∧ j.1 = (false,b)
      then overlap b j.2.val i.2.val else 0 := by
  cases b <;> simp [sitePair,pairOp,tensor,unitM,bare,overlap,ite_mul,and_comm]

theorem site_norm (b : Bool) (K : ℕ) : Bnd (sitePair b K) 1 := by
  cases b
  · exact (pair_bound K).T
  exact pair_bound _

def trim (K : ℕ) := diagonal (fun i : Ion K => if i.2.val < K then (1:ℝ) else 0)

theorem trim_norm (K : ℕ) : Bnd (trim K) 1 :=
  Bnd.diag zero_le_one (by intro i;split <;> simp)

theorem lower_shift (b : Bool) (K : ℕ) :
    ladder K * sitePair b K =
      trim K * ((2 * sign b) • sitePair b K + sitePair b K * ladder K) := by
  ext i j
  rw [trim,diagonal_mul]
  by_cases z : i.2.val < K
  · rw [ite_eq_left z,one_mul,step _ _ _ z,Matrix.add_apply,product_down,
      Matrix.smul_apply,smul_eq_mul]
    simp only [site_entry,after,prev]
    split
    · exact increment _ _ _
    simp
  rw [ite_eq_right z,zero_mul,tip _ _ _ z]

theorem atom_comm (b : Bool) (K : ℕ) :
    br (diagonal atom) (sitePair b K) = (2*sign b) •
      ((ladder K)ᵀ * sitePair b K + sitePair b K * ladder K) := by
  ext i j
  rw [br_diag,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,product_down,product_up]
  simp only [site_entry,prev]
  split
  · next h =>
      simp only [atom,h.1,h.2,Bool.false_eq_true,ite_false,add_zero]
      exact level_diff _ _ _
  simp

end Kubo
end HH
