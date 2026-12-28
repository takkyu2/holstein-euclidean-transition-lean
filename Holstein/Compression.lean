module

public import Holstein.WordLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace HH
namespace Word

open Matrix

open Heat

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {e : I → J}

def inclusion (e : I → J) : Matrix J I ℂ :=
  of fun j i => if j = e i then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem inc_left (e : I → J) (A : COp J) (i : I) (j : J) :
    ((inclusion e)ᵀ * A) i j = A (e i) j := by
  simp [inclusion,Matrix.mul_apply]

omit [Fintype I] [DecidableEq I] in
theorem inc_compress (e : I → J) (A : COp J) :
    (inclusion e)ᵀ * A * inclusion e = A.submatrix e e := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [inc_left]
  simp only [inclusion,of_apply,mul_ite,mul_one,mul_zero,
    Fintype.sum_ite_eq',submatrix_apply]

omit [Fintype I] in
theorem inc_isometry (a : Function.Injective e) :
    (inclusion e)ᵀ * inclusion e = 1 := by
  have h := inc_compress e 1
  rw [Matrix.mul_one] at h
  rw [h]
  ext
  simp only [submatrix_apply,Matrix.one_apply,a.eq_iff]

def embedC (e : I → J) (M : COp I) : COp J :=
  inclusion e * M * (inclusion e)ᵀ

omit [Fintype J] [DecidableEq I] in
theorem embedC_padding (a : Function.Injective e) (M : Op I) :
    embedC e (complexify M) = complexify (pad e M) := by
  ext i j
  rw [embedC,Matrix.mul_apply]
  have v (k : I) : (inclusion e * complexify M) i k = spread e (fun l => M l k) i := by
    rw [Matrix.mul_apply]
    by_cases h : i ∈ Set.range e
    · obtain ⟨l,rfl⟩ := h
      rw [spread_on a]
      rw [sum_eq_single l]
      · simp [inclusion,complexify]
      · intro k _ d; simp [inclusion,a.ne d.symm]
      · simp
    · rw [spread_off _ h,sum_eq_zero,Complex.ofReal_zero]
      exact fun l _ => by simp [inclusion,show i ≠ e l from fun u => h ⟨l,u.symm⟩]
  by_cases k : j ∈ Set.range e
  · obtain ⟨l,rfl⟩ := k
    rw [sum_eq_single l]
    case h₀ => intro k _ d; simp [inclusion,a.ne d.symm]
    case h₁ => simp
    rw [v]
    simp only [inclusion,transpose_apply,of_apply,ite_true,mul_one,complexify,map_apply]
    by_cases h : i ∈ Set.range e
    · obtain ⟨r,rfl⟩ := h
      rw [pad_row a,spread_on a,spread_on a]
    · rw [pad_off M h,spread_off _ h,Pi.zero_apply]
  · have h : pad e M i j = 0 := by
      by_cases u : i ∈ Set.range e
      · obtain ⟨r,rfl⟩ := u
        rw [pad_row a,spread_off _ k]
      · rw [pad_off M u]; rfl
    simp only [complexify,map_apply,h,Complex.ofReal_zero]
    rw [sum_eq_zero]
    exact fun l _ => by simp [inclusion,show j ≠ e l from fun u => k ⟨l,u.symm⟩]

theorem embedC_mul (a : Function.Injective e) (M N : COp I) :
    embedC e (M*N) = embedC e M * embedC e N := by
  simp only [embedC,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inclusion e)ᵀ,inc_isometry a,Matrix.one_mul]

theorem pad_mul (a : Function.Injective e) (M N : Op I) :
    pad e (M*N) = pad e M * pad e N := by
  have h := embedC_mul a (complexify M) (complexify N)
  rw [← cMul,embedC_padding a,embedC_padding a,embedC_padding a,← cMul] at h
  exact Matrix.ext fun i j => Complex.ofReal_injective (congrFun (congrFun h i) j)

end Word
end HH
