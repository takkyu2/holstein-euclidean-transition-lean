module

public import Holstein.MaskPoint

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Period

variable {ρ₀ : Option Bool}

open Word Matrix Heat Flow Macro EndTrace Phase Port Bridge Bundle Transition Relay Sew

variable {N : ℕ} [NeZero N] {V : Type} [Fintype V] [DecidableEq V]

theorem grid_color (R : Trial ρ₀) (s : 2*R.m < N) (u : ℝ) (a : V → Color) (i j : Space R V) :
    (∑ y : V → Tri.Dial N, (tray R u (dialAt a y) : ℂ) * pad R (style u ∘ dialAt a y) i j) =
      (((exp (u * (numberQ i / R.m)) * fieldMask R a i):ℝ):ℂ) * (1 : COp (Space R V)) i j := by
  let p (v : V) (y : Tri.Dial N) := (chip R N u (a v):ℂ) *
    entry R u (a v,y) (split R V i v) (split R V j v)
  have h (y : V → Tri.Dial N) :
      (tray R u (dialAt a y) : ℂ) * pad R (style u ∘ dialAt a y) i j = ∏ v, p v (y v) := by
    simp only [tray,Complex.ofReal_prod,p,prod_mul_distrib]
    rfl
  simp_rw [h]
  rw [← Fintype.prod_sum p]
  have q : (∏ v, (1 : COp (Basis (Fin R.m) R.K)) (split R V i v) (split R V j v)) =
      (1 : COp (Space R V)) i j := by
    rw [← pack_apply (fun _ : V => (1 : COp (Basis (Fin R.m) R.K))),pack_one,
      Matrix.one_apply,Matrix.one_apply]
    simp only [(split R V).injective.eq_iff]
  simp only [p,single_color R s u,prod_mul_distrib,q,← Complex.ofReal_prod,← Real.exp_sum,
    ← Finset.mul_sum,← Finset.sum_div,number_eq,fieldMask]

theorem integrate_color (R : Trial ρ₀) (s : 2*R.m < N) (u : ℝ) (a : V → Color)
    (A : COp (Space R V)) :
    (∑ y : V → Tri.Dial N, (tray R u (dialAt a y) : ℂ) *
      trace (Sew.pad R (style u ∘ dialAt a y) * A)) =
      ∑ i, (((exp (u * (numberQ i / R.m)) * fieldMask R a i):ℝ):ℂ) * A i i := by
  simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul,grid_color R s u]
  simp [Matrix.one_apply, mul_ite,ite_mul]

end Period
end HH
