module

public import Holstein.GaugeForm

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Gauge

open Word Matrix Product Heat Flow Macro Transport

variable {I : Type} [Fintype I] [DecidableEq I] {A H U F : Op I} {p : I → ℝ} {a β : ℝ}


def dress (p : I → ℝ) (A : Op I) : Op I := of fun i j => exp (p i-p j) * A i j

omit [Fintype I] [DecidableEq I] in
theorem dress_scale (p : I → ℝ) (A : Op I) (r : ℝ) :
    dress p (r • A) = r • dress p A := by
  ext i j
  simp only [dress,of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

omit [Fintype I] [DecidableEq I] in
theorem dress_add (p : I → ℝ) (A B : Op I) :
    dress p (A + B) = dress p A + dress p B := by
  ext i j
  simp [dress,mul_add]

omit [Fintype I] [DecidableEq I] in
theorem dress_sub (p : I → ℝ) (A B : Op I) :
    dress p (A - B) = dress p A - dress p B := by
  ext i j
  simp [dress,mul_sub]

omit [Fintype I] [DecidableEq I] in
theorem dress_sum {J : Type} [Fintype J] (p : I → ℝ) (f : J → Op I) :
    dress p (∑ i, f i) = ∑ i, dress p (f i) := by
  ext i j
  simp only [dress,of_apply,Matrix.sum_apply,Finset.mul_sum]

omit [Fintype I] in
theorem dress_diag (p z : I → ℝ) : dress p (diagonal z) = diagonal z := by
  ext i j
  by_cases h : i=j <;> simp [dress,h]

theorem dress_exp [Nonempty I] (p : I → ℝ) (A : Op I) (i j : I) :
    NormedSpace.exp (complexify (dress p A)) i j =
      (exp (p i-p j) : ℂ) * NormedSpace.exp (complexify A) i j := by
  let D : COp I := diagonal (fun i => (exp (p i) : ℂ))
  have z : complexify (dress p A) * D = D * complexify A := by
    ext x y
    simp only [D,mul_diagonal,diagonal_mul,complexify,map_apply,dress,of_apply,
      exp_sub,Complex.ofReal_mul,Complex.ofReal_div]
    field_simp
  have q := congrArg (fun X : COp I => X i j) (heat_pass z)
  simp only [D,mul_diagonal,diagonal_mul] at q
  rw [exp_sub,Complex.ofReal_div,div_mul_eq_mul_div]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')).mpr q

end Gauge
end HH
