module

public import Holstein.SewEven

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Sew

open Word Matrix Heat Flow Macro Transport EndTrace Moment Phase Port Bridge Bundle Transition Relay

variable {I R : Type} [Fintype I] [DecidableEq I] [CommSemiring R]


def twist (p : I → R) (A : Matrix I I R) : Matrix I I R :=
  of fun i j => p i * p j * A i j

omit [Fintype I] [DecidableEq I] in
theorem twist_at (p : I → R) (A : Matrix I I R) (i j : I) :
    twist p A i j = p i * p j * A i j := rfl

omit [DecidableEq I] in
theorem twist_mul {p : I → R} (h : ∀ i, p i * p i = 1) (A B : Matrix I I R) :
    twist p (A*B) = twist p A * twist p B := by
  ext i j
  simp only [twist_at,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  calc
    _ = p i * p j * (A i k * B k j) * (p k * p k) := by rw [h,mul_one]
    _ = _ := by ring

omit [Fintype I] in
theorem twist_diag {p : I → R} (h : ∀ i, p i * p i = 1) (d : I → R) :
    twist p (diagonal d) = diagonal d := by
  ext i j
  by_cases e : i=j <;> simp [e,twist_at,h]

omit [Fintype I] [DecidableEq I] in
theorem twist_fixed {p : I → R} (h : ∀ i, p i * p i = 1) {A : Matrix I I R}
    (q : ∀ i j, A i j ≠ 0 → p i = p j) : twist p A = A := by
  ext i j
  by_cases e : A i j = 0
  · simp [twist_at,e]
  rw [twist_at,q i j e,h,one_mul]

omit [Fintype I] [DecidableEq I] in
theorem twist_T (p : I → R) (A : Matrix I I R) :
    twist p Aᵀ = (twist p A)ᵀ := by
  ext i j;simp only [twist_at,transpose_apply,mul_comm (p i) (p j)]

omit [Fintype I] [DecidableEq I] in
theorem twist_sum (p : I → R) {E : Type} (s : Finset E) (A : E → Matrix I I R) :
    twist p (∑ i ∈ s, A i) = ∑ i ∈ s, twist p (A i) := by
  ext i j;simp only [twist_at,Matrix.sum_apply,Finset.mul_sum]

omit [Fintype I] [DecidableEq I] in
theorem twist_scalar (p : I → R) (x : R) (A : Matrix I I R) :
    twist p (x • A) = x • twist p A := by
  ext i j;simp only [twist_at,Matrix.smul_apply,smul_eq_mul];ring

end Sew
end HH
