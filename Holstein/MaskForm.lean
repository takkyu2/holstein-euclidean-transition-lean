module

public import Holstein.Sesqui

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B : COp I} {a b : ℝ}

open scoped Classical

def keep (p : I → Prop) (u : I → ℂ) : I → ℂ := fun i => if p i then u i else 0
def restr (p : I → Prop) (A : COp I) : COp I :=
  of fun i j => if p i ∧ p j then A i j else 0

omit [DecidableEq I]
theorem sq_keep (p : I → Prop) (u : I → ℂ) : squares (keep p u) ≤ squares u := by
  exact sum_le_sum fun i _ => by simp only [keep];split <;> simp

theorem ses_restr (p : I → Prop) (A : COp I) (u v) :
    ses (restr p A) u v = ses A (keep p u) (keep p v) := by
  simp only [ses,innerC,mulVec,dotProduct,restr,of_apply,keep,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : p i <;> by_cases k : p j <;> simp [h,k]

theorem ses_cut (p : I → Prop) (h : Control A a) (v) :
    ‖ses (A-restr p A) v v‖ ≤ 2 * a * lengthC v * lengthC (v - keep p v) := by
  rw [ses_sub,ses_restr]
  exact h.diff _ _ (sq_keep p v)

theorem ses_zero (p : I → Prop) (h : Control A a) (zero : ∀ i j, p i → p j → A i j = 0) (v) :
    ‖ses A v v‖ ≤ 2 * a * lengthC v * lengthC (v - keep p v) := by
  have e : restr p A = 0 := by
    ext i j
    simp only [restr,of_apply,Matrix.zero_apply,ite_eq_right_iff]
    exact fun k => zero _ _ k.1 k.2
  simpa only [e,sub_zero] using ses_cut p h v

theorem form_add (A B : COp I) (v) : form (A+B) v = form A v + form B v :=
  congrArg Complex.re (ses_add A B v v)

theorem form_smul_le (z : ℂ) (A : COp I) (v) :
    form (z • A) v ≤ ‖z‖ * ‖ses A v v‖ := by
  refine (Complex.re_le_norm (ses (z • A) v v)).trans_eq ?_
  rw [ses_scale,norm_mul]

theorem form_sum {J : Type} (s : Finset J) (f : J → COp I) (v) :
    form (∑ j ∈ s, f j) v = ∑ j ∈ s, form (f j) v := by
  rw [show form (∑ j ∈ s, f j) v = (ses (∑ j ∈ s, f j) v v).re from rfl,ses_sum,Complex.re_sum]
  rfl

end Product
end HH
