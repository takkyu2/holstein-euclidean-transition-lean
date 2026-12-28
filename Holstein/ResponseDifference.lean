module

public import Holstein.ResponseZ
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
noncomputable section

open Finset Filter Topology Real
open scoped Matrix.Norms.Operator ComplexConjugate
namespace HH
namespace Product

open Word Matrix

variable {f g : ℂ → ℂ}

theorem second_estimate (a : Differentiable ℂ f) (b : Differentiable ℂ g)
    {R : ℝ} (h : ∀ z, ‖z‖ ≤ 1/4 → ‖f z-g z‖ ≤ R) :
    |onReal (deriv (deriv f)) 0 - onReal (deriv (deriv g)) 0| ≤ 32*R := by
  have p := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c:=0) (f:=f-g) (C:=R) 2 (by norm_num : (0:ℝ)<1/4)
    (a.sub b).differentiableOn.diffContOnCl (fun z l =>
      h z (by rw [Metric.mem_sphere,dist_zero_right] at l;exact l.le))
  have e : deriv (f-g) = deriv f - deriv g := funext fun z => deriv_sub (a z) (b z)
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,e,deriv_sub (a.deriv _) (b.deriv _)] at p
  rw [onReal,onReal,Complex.ofReal_zero,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (p.trans_eq (by norm_num [Nat.factorial];ring))

theorem gap_estimate (a : Differentiable ℂ f) (b : Differentiable ℂ g)
    (e : ∀ z, f (-z) = f z) (l : ∀ z, g (-z) = g z)
    (p : 0 < onReal f 0) (q : onReal g 0 = onReal f 0)
    {R : ℝ} (h : ∀ z, ‖z‖ ≤ 1/4 → ‖f z-g z‖ ≤ onReal f 0 * R) :
    |curvature f - curvature g| ≤ 32*R := by
  rw [curvature,curvature,(second a e p.ne').deriv,
    (second b l (q.trans_ne p.ne')).deriv,q,neg_sub_neg,abs_sub_comm,← sub_div,
    abs_div,abs_of_pos p,div_le_iff₀ p]
  exact (second_estimate a b h).trans_eq (by ring)

end Product
end HH
