module

public import Holstein.ProductLimit

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator
namespace HH
namespace Product

open Word Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {A B : COp I} {a b : ℝ}

def innerC (v w : I → ℂ) : ℂ := ∑ i, conj (v i) * w i
def form (A : COp I) (v : I → ℂ) : ℝ := (innerC v (A *ᵥ v)).re

omit [DecidableEq I] in
theorem sq_nn (v : I → ℂ) : 0 ≤ squares v := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem dot_sq (v w : I → ℂ) : ‖v ⬝ᵥ w‖^2 ≤ squares v * squares w := by
  unfold dotProduct
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_mul,squares]
  exact sum_mul_sq_le_sq_mul_sq ..

omit [DecidableEq I] in
theorem form_sq (A : COp I) (v : I → ℂ) :
    squares (A *ᵥ v) ≤ hs2 A * squares v := by
  rw [hs2_rows,sum_mul]
  exact sum_le_sum fun i _ => dot_sq (A i) v

omit [DecidableEq I] in
theorem inner_sq (v w : I → ℂ) : ‖innerC v w‖^2 ≤ squares v * squares w := by
  simpa [innerC,dotProduct,squares] using dot_sq (fun i => conj (v i)) w

omit [DecidableEq I] in
theorem squares_scale (z : ℂ) (v : I → ℂ) :
    squares (z • v) = ‖z‖^2*squares v := by
  simp only [squares,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_sum]

omit [DecidableEq I] in
theorem squares_real (z : ℝ) (v : I → ℂ) :
    squares (z • v) = z^2*squares v := by
  simp only [squares,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]

omit [DecidableEq I] in
theorem square_add (v w : I → ℂ) (z : ℝ) :
    squares (v+z • w) = squares v + (2*z)*(innerC v w).re + z^2*squares w := by
  simp only [squares,innerC,Complex.re_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

end Product
end HH
