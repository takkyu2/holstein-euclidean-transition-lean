module

public import Holstein.TraceDissipate

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B : COp I} {a b : ℝ}

def lengthC (u : I → ℂ) := √(squares u)
def ses (A : COp I) (u v : I → ℂ) := innerC u (A *ᵥ v)
def Control (A : COp I) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ u v, ‖ses A u v‖ ≤ a * lengthC u * lengthC v

omit [DecidableEq I]
theorem length_nn (u : I → ℂ) : 0 ≤ lengthC u := sqrt_nonneg _
theorem length_sq (u : I → ℂ) : lengthC u ^ 2 = squares u := sq_sqrt (sq_nn _)

theorem control_op (h : OpBound A a) : Control A a := by
  have p := h.1
  refine ⟨p,fun u v => le_of_sq_le_sq ?_ (by unfold lengthC; positivity)⟩
  rw [mul_pow,mul_pow,length_sq,length_sq]
  exact (inner_sq u (A *ᵥ v)).trans
    ((mul_le_mul_of_nonneg_left (h.2 v) (sq_nn u)).trans_eq (by ring))

theorem Control.mono (h : Control A a) (e : a ≤ b) : Control A b :=
  ⟨h.1.trans e, fun u v => (h.2 u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (length_nn _)) (length_nn _))⟩

theorem ses_add (A B : COp I) (u v) : ses (A+B) u v = ses A u v + ses B u v := by
  simp only [ses,innerC,add_mulVec,Pi.add_apply,mul_add,sum_add_distrib]

theorem ses_sub (A B : COp I) (u v) : ses (A-B) u v = ses A u v - ses B u v := by
  simp only [ses,innerC,sub_mulVec,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem ses_scale (z : ℂ) (A : COp I) (u v) : ses (z • A) u v = z * ses A u v := by
  simp only [ses,innerC,smul_mulVec,Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,← mul_sum]

theorem ses_sum {J : Type} (s : Finset J) (f : J → COp I) (u v) :
    ses (∑ j ∈ s, f j) u v = ∑ j ∈ s, ses (f j) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ses,innerC]
  | insert a s h ih => rw [sum_insert h,sum_insert h,ses_add,ih]

theorem Control.scale (h : Control A a) (z : ℂ) : Control (z • A) (‖z‖ * a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,fun u v => ?_⟩
  rw [ses_scale,norm_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h.2 u v) (norm_nonneg _)

theorem Control.sum {J : Type} {s : Finset J} {f : J → COp I} {g : J → ℝ}
    (h : ∀ j ∈ s, Control (f j) (g j)) : Control (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  refine ⟨sum_nonneg fun i k => (h i k).1,fun u v => ?_⟩
  rw [ses_sum,Finset.sum_mul,Finset.sum_mul]
  exact (norm_sum_le ..).trans (sum_le_sum fun i t => (h i t).2 u v)

theorem Control.same (h : Control A a) (v) : ‖ses A v v‖ ≤ a*squares v := by
  simpa only [mul_assoc,← sq,length_sq] using h.2 v v

theorem Control.form (h : Control A a) (v) : Product.form A v ≤ a*squares v :=
  (Complex.re_le_norm _).trans (h.same v)

theorem Control.diff (h : Control A a) (u v : I → ℂ) (e : squares v ≤ squares u) :
    ‖ses A u u - ses A v v‖ ≤ 2*a*lengthC u*lengthC (u-v) := by
  have p : ses A u u - ses A v v = ses A (u-v) u + ses A v (u-v) := by
    simp only [ses,innerC,Pi.sub_apply,map_sub,sub_mul,mulVec_sub,mul_sub,sum_sub_distrib]
    abel
  rw [p]
  refine (norm_add_le ..).trans ((add_le_add (h.2 _ _) (h.2 _ _)).trans ?_)
  have s := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) h.1) (length_nn (u-v))
  change a * lengthC v * _ ≤ a * lengthC u * _ at s
  linarith only [s]

end Product
end HH
