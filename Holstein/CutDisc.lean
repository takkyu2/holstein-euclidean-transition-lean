module

public import Holstein.SplitTrace

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {J : Type} [Fintype J] [DecidableEq J]
    {F A : COp J} {D R : ℝ} {E : J → ℝ}

open scoped Classical

omit [DecidableEq J] in
theorem off_sq (p : J → Prop) (e : ∀ i, 0 ≤ E i)
    (h : ∀ i, ¬ p i → (2*D*R)^2 ≤ E i) (v : J → ℂ) :
    (2*D*R*lengthC (v - keep p v))^2 ≤ ∑ i, E i * ‖v i‖^2 := by
  rw [mul_pow,length_sq,squares,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,keep]
  split
  · rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (e i) (sq_nonneg _)
  next a =>
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (h i a) (sq_nonneg _)

theorem cut_form (p : J → Prop) (c : Control A D) (e : ∀ i, 0 ≤ E i)
    (h : ∀ i, ¬ p i → (2*D*R)^2 ≤ E i) {z : ℂ} (g : ‖z‖ < R) (v : J → ℂ) :
    form (diagonalC E + A + z • (restr p A - A)) v ≤
    -(∑ i, E i / 2 * ‖v i‖^2) + (D+1/2) * squares v := by
  have u := (form_smul_le z (restr p A - A) v).trans (mul_le_mul g.le
    (show ‖ses (restr p A - A) v v‖ ≤ 2*D*lengthC v*lengthC (v-keep p v) by
      rw [ses_sub,norm_sub_rev,← ses_sub]
      exact ses_cut p c v)
    (norm_nonneg _) ((norm_nonneg z).trans g.le))
  have k := off_sq p e h v
  have b := sq_nonneg (lengthC v - 2*D*R*lengthC (v-keep p v))
  rw [sub_sq,length_sq] at b
  have a : ∑ i, E i / 2 * ‖v i‖^2 = (∑ i, E i * ‖v i‖^2)/2 := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [form_add,form_add,form_base,a]
  linarith only [u,k,b,c.form v]

theorem cut_bound [Nonempty J] (p : J → Prop) (c : Control A D) (e : ∀ i, 0 ≤ E i)
    (h : ∀ i, ¬ p i → (2*D*R)^2 ≤ E i) (r : 1 < R) (f : UnitBound F) :
    ‖trace (F * NormedSpace.exp (diagonalC E + restr p A)) -
      trace (F * NormedSpace.exp (diagonalC E + A))‖ ≤
      2 * (exp (D+1/2) * traceZ (fun i => E i / 2) 1) / R := by
  have k := affine_estimate (fun i => E i / 2) f r (fun _ g => cut_form p c e h g)
  rw [add_assoc,add_sub_cancel] at k
  exact k

end Product
end HH
