module

public import Holstein.Euler

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator
namespace HH
namespace Product

open Word Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {A B : COp I} {a b : ℝ}

def diagonalC (E : I → ℝ) : COp I := diagonal (fun i => (-E i : ℂ))

theorem ray_identity (E : I → ℝ) (t : ℝ) :
    NormedSpace.exp (t • diagonalC E) = ray E t := by
  rw [diagonalC,← diagonal_smul,Matrix.exp_diagonal,ray]
  congr 1
  funext i
  simp only [Pi.coe_exp,Pi.smul_apply,Complex.real_smul,Complex.exp_eq_exp_ℂ,mul_neg,neg_mul]

theorem exp_const (I : Type) [Fintype I] [DecidableEq I] (c : ℝ) :
    NormedSpace.exp (c • (1 : COp I)) = exp c • (1 : COp I) := by
  rw [← diagonal_one,← diagonal_smul,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  simp only [Pi.coe_exp,Pi.smul_apply,Complex.real_smul,mul_one,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]

omit [DecidableEq I] in
theorem form_scale (A : COp I) (v : I → ℂ) (t : ℝ) : form (t • A) v = t * form A v := by
  simp only [form,innerC,smul_mulVec,Pi.smul_apply,Complex.real_smul,mul_left_comm _ (t:ℂ),
    ← mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem repeated_holder (E : I → ℝ) (p : UnitBound A) (q : UnitBound B)
    (n : ℕ) (h : 0 < n) :
    ‖trace (A * (ray E (step n) * B)^n)‖ ≤ traceZ E 1 := by
  let l : Slots I := List.replicate n (step n,B)
  have z : Bounded l := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact ⟨by change 0 ≤ step n;unfold step; positivity,q⟩
  have t := trace_word E l z p unit_id (le_refl (0:ℝ))
  have e : duration l = 1 := by
    simp [l,duration,step,nsmul_eq_mul,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)]
  have y : ray E (0:ℝ) = 1 := by simp [ray]
  simpa only [e,zero_add,y,Matrix.mul_one,l,product,List.map_replicate,List.prod_replicate] using t

end Product
end HH
