module

public import Holstein.AnalyticHeat

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {e : I → J}

open scoped Classical

def exterior (e : I → J) : COp J :=
  diagonal fun j => if j ∈ Set.range e then 0 else 1

omit [Fintype I] [DecidableEq I] in
theorem inclusion_apply (e : I → J) (A : COp J) (j : J) (i : I) :
    (A * inclusion e) j i = A j (e i) := by
  simp [inclusion,Matrix.mul_apply]

omit [DecidableEq I] [Fintype J] in
theorem include_row (h : Function.Injective e) (A : Matrix I J ℂ) (i : I) (j : J) :
    (inclusion e * A) (e i) j = A i j := by
  simp [Matrix.mul_apply,inclusion,h.eq_iff]

omit [DecidableEq I] [Fintype J] in
theorem include_missing (k : J) (h : k ∉ Set.range e) (A : Matrix I J ℂ) (j : J) :
    (inclusion e * A) k j = 0 := by
  simp [Matrix.mul_apply,inclusion,show ∀ i, k ≠ e i from fun i hi => h ⟨i,hi.symm⟩]

omit [DecidableEq I] [Fintype J] in
theorem split_identity (h : Function.Injective e) :
    inclusion e * (inclusion e)ᵀ + exterior e = 1 := by
  ext i j
  rw [Matrix.add_apply,exterior,diagonal_apply,Matrix.one_apply]
  by_cases g : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := g
    rw [include_row h]
    rw [ite_eq_left (Set.mem_range_self k)]
    by_cases q : e k = j
    · subst j; simp [inclusion]
    · simp [inclusion,q,Ne.symm q]
  · rw [include_missing i g]
    rw [ite_eq_right g];simp

def separated (e : I → J) (E : J → ℝ) (A : COp J) :=
  diagonalC E + restr (fun j => j ∈ Set.range e) A

theorem in_block (h : Function.Injective e) (E : J → ℝ) (A : COp J) :
    separated e E A * inclusion e =
      inclusion e * (diagonalC (E ∘ e) + A.submatrix e e) := by
  ext j i
  rw [inclusion_apply]
  by_cases g : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := g
    simp [separated,diagonalC,diagonal_apply,restr,h.eq_iff,
      inclusion,Matrix.mul_apply]
  · have s (i) : j ≠ e i := fun l => g ⟨i,l.symm⟩
    simp [separated,diagonalC,diagonal_apply,restr,s,inclusion,Matrix.mul_apply]
    exact fun x a => (s x a.symm).elim

omit [DecidableEq I] in
theorem out_block (e : I → J) (E : J → ℝ) (A : COp J) :
    separated e E A * exterior e = exterior e * diagonalC E := by
  ext i j
  simp only [separated,exterior,mul_diagonal,Matrix.add_apply,restr,of_apply,
    diagonalC,diagonal_apply]
  by_cases h : i = j
  · subst i;split_ifs <;> simp_all
  · simp only [h,ite_false,zero_add]
    by_cases k : j ∈ Set.range e <;> simp [k]

end Product
end HH
