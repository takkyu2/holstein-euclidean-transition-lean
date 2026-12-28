module

public import Holstein.ResponseZ

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Fold

open Word Matrix

variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Conjugation here is entrywise. In particular, it preserves word order. -/
def twin (A : COp I) (B : COp J) : COp (I × J) :=
  of fun i j => conj (A i.1 j.1) * B i.2 j.2

omit [Fintype I] [Fintype J] in
theorem twin_id : twin (1 : COp I) (1 : COp J) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = k <;> by_cases r : j = l <;> simp [twin,Matrix.one_apply,h,r]

omit [DecidableEq I] [DecidableEq J] in
theorem twin_mul (A A' : COp I) (B B' : COp J) :
    twin (A*A') (B*B') = twin A B * twin A' B' := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [twin,of_apply,Matrix.mul_apply,map_sum,map_mul,Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] [DecidableEq J] in
theorem twin_trace (A : COp I) (B : COp J) :
    trace (twin A B) = conj (trace A) * trace B := by
  simp only [twin,trace,diag_apply,of_apply,Fintype.sum_prod_type,map_sum,
    Finset.sum_mul_sum]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem twin_real (A : COp I) (B : COp J) (x y : ℝ) :
    twin (x • A) (y • B) = (x*y) • twin A B := by
  ext
  simp [twin,Complex.real_smul]
  ring

theorem local_mul (A : COp I) (B : COp J) (x : ℝ) :
    twin (1+x • A) (1+x • B) = (1+x • twin A 1)*(1+x • twin 1 B) := by
  rw [show (1+x • A : COp I) = (1+x • A)*1 by simp,
    show (1+x • B : COp J) = 1*(1+x • B) by simp,twin_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← twin_id]
    ext; simp [twin,Complex.real_smul];ring
  · rw [← twin_id]
    ext; simp [twin,Complex.real_smul];ring

/-- A finite block with one matrix for each channel through the cut. -/
structure Side (P : Type) where
  state : Type
  [finite : Fintype state]
  [dec : DecidableEq state]
  [occupied : Nonempty state]
  bulk : COp state
  arm : P → COp state
  probe : COp state

attribute [instance] Side.finite Side.dec Side.occupied

end Fold
end HH
